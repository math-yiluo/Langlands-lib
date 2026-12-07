import Langlands.Shimura.Unitary.HarrisClozelFibreGeometricSum
import Langlands.TraceFormula.CompactTwistedTraceGeometry

/-! # The twisted geometric expansion of the norm-one division group by regular norm fibres

Suppose every contributing rational twisted class of the norm-one Harris division group has
regular twisted norm. Then the classes fall into the rational twisted classes meeting finitely
many regular twisted norm fibres. Suppose moreover that for each of these fibres some real place
of its fixed field has a sign translation preserving the fibre orbital integrals. Then the
geometric side of the twisted simple trace formula is a sum over these fibres. Each fibre
contributes the volume of the quotient of its centralizer by the rational points of the
centralizer, times half the total weight of the quadratic idèle norm classes of the fibre. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MeasureTheory NumberField
open scoped TensorProduct
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Partition

/-- **A sum over a partition by least indices.** Let `I k` be finite sets of indices such that
`k ∈ I k`, and `I j = I k` whenever `j ∈ I k`. Then the sets `I k` for the indices `k` that
are the least element of their own set partition all indices, and a sum over all indices is the
sum over these least indices of the sums over their sets. -/
theorem sum_eq_sum_leastIndices {m : ℕ} {M : Type*} [AddCommMonoid M]
    (I : Fin m → Finset (Fin m)) (hmem : ∀ k, k ∈ I k)
    (hconst : ∀ j k, j ∈ I k → I j = I k) (a : Fin m → M) :
    ∑ j, a j = ∑ k ∈ Finset.univ.filter (fun k => k ∈ I k ∧ ∀ j ∈ I k, k ≤ j),
      ∑ j ∈ I k, a j := by
  classical
  set R := Finset.univ.filter (fun k => k ∈ I k ∧ ∀ j ∈ I k, k ≤ j) with hR
  have hdisj : (R : Set (Fin m)).PairwiseDisjoint I := by
    intro k hk k' hk' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hjk hjk'
    apply hne
    have hkk : I k = I k' := (hconst j k hjk).symm.trans (hconst j k' hjk')
    have hk1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2.2
    have hk2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hk')).2.2
    refine le_antisymm (hk1 k' ?_) (hk2 k ?_)
    · rw [hkk]
      exact hmem k'
    · rw [← hkk]
      exact hmem k
  have hcover : R.biUnion I = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    have hmin := Finset.min'_mem (I j) ⟨j, hmem j⟩
    have hI := hconst _ _ hmin
    rw [Finset.mem_biUnion]
    refine ⟨(I j).min' ⟨j, hmem j⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun i hi => ?_⟩
      · rw [hI]
        exact hmin
      · rw [hI] at hi
        exact Finset.min'_le _ _ hi
    · rw [hI]
      exact hmem j
  rw [← Finset.sum_biUnion hdisj, hcover]

/-- **Moving a norm condition along a twisted conjugation.** Let `nrm` change by conjugation
under twisted conjugation, and let `Γ` be stable under `θ`. If some point of `Γ` with the same
norm as `x` is twisted conjugate to `z` under `Γ`, then for every `g ∈ Γ` some point of `Γ` with
the same norm as the twisted conjugate of `x` by `g` is twisted conjugate to `z` under `Γ`. -/
theorem exists_twistedConjugate_norm_eq_twistedConj {G M : Type*} [Group G] [Group M]
    (Γ : Subgroup G) (θ : G →* G) (hθΓ : ∀ g ∈ Γ, θ g ∈ Γ) (nrm : G → M) (c : G → M)
    (hn : ∀ g x, nrm (twistedConj θ g x) = (c g)⁻¹ * nrm x * c g)
    {g x z : G} (hg : g ∈ Γ) (h : ∃ y ∈ Γ, nrm y = nrm x ∧ IsTwistedConjugate Γ θ z y) :
    ∃ y ∈ Γ, nrm y = nrm (twistedConj θ g x) ∧ IsTwistedConjugate Γ θ z y := by
  obtain ⟨y, hy, hny, hzy⟩ := h
  refine ⟨twistedConj θ g y, ?_, ?_, hzy.trans ⟨g, hg, rfl⟩⟩
  · rw [twistedConj_apply]
    exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hg) hy) (hθΓ g hg)
  · rw [hn, hn, hny]

end Partition

section Fibre

open Langlands.ClassFieldTheory.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "σ" => D.toSecondKindInvolution
local notation "s" => D.involution.baseChange (Adeles E)
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Nd" => normOneSubgroup F Gd
local notation "Γ" => rationalNormOneSubgroup F Gd
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

private local instance (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    Field (D.toSecondKindInvolution.involution.normCentralizer δ) :=
  regularNormCentralizerField D.toSecondKindInvolution δ hreg.out
private local instance (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional E (D.toSecondKindInvolution.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    Algebra.IsQuadraticExtension (regularNormFixedField D.toSecondKindInvolution δ)
      (D.toSecondKindInvolution.involution.normCentralizer δ) :=
  regularNorm_isQuadraticExtension D.toSecondKindInvolution δ
private local instance (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional (regularNormFixedField D.toSecondKindInvolution δ)
      (D.toSecondKindInvolution.involution.normCentralizer δ) :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (D.toSecondKindInvolution.involution.normCentralizer δ) :=
  NumberField.of_module_finite E _
private local instance (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

omit [Algebra.IsCentral F A] in
private theorem coord_twistedConj (g x : Nd) :
    coord (twistedConj θN g x).val =
      twistedConj (s).inverseUnits (coord g.val) (coord x.val) := by
  have ht : coord (θN g).val = (s).inverseUnits (coord g.val) :=
    divisionAdelicTensorUnitsEquiv_involution D g.val
  rw [twistedConj_apply, twistedConj_apply, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv, _root_.map_mul, _root_.map_mul, _root_.map_inv, ht]

omit [Algebra.IsCentral F A] in
private theorem twistedNorm_coord_twistedConj (g x : Nd) :
    (s).twistedNorm (coord (twistedConj θN g x).val) =
      (coord g.val)⁻¹ * (s).twistedNorm (coord x.val) * coord g.val := by
  rw [coord_twistedConj, twistedNorm_twistedConj]

omit [Algebra.IsCentral F A] in
private theorem mem_divisionFibreIndices_iff' (δ : Aˣ) {m : ℕ} (r : Fin m → Γ) (j : Fin m) :
    j ∈ divisionFibreIndices D δ r ↔ ∃ y ∈ Γ,
      (s).twistedNorm (coord y.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ) ∧
        IsTwistedConjugate Γ θN (r j : Nd) y := by
  rw [mem_divisionFibreIndices]
  constructor
  · rintro ⟨q, hq, hc⟩
    exact ⟨_, MonoidHom.mem_range.mpr ⟨q, rfl⟩, hq, hc⟩
  · rintro ⟨y, hy, hq, hc⟩
    obtain ⟨q, rfl⟩ := MonoidHom.mem_range.mp hy
    exact ⟨q, hq, hc⟩

omit [Algebra.IsCentral F A] in
/-- An index whose point lies in the twisted norm fibre of `δ` belongs to the fibre indices
of `δ`. -/
theorem self_mem_divisionFibreIndices (δ : Aˣ) {m : ℕ} (r : Fin m → Γ) (k : Fin m)
    (hk : (s).twistedNorm (coord (r k : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    k ∈ divisionFibreIndices D δ r :=
  (mem_divisionFibreIndices_iff' D δ r k).mpr
    ⟨r k, (r k).property, hk, IsTwistedConjugate.refl _ _ _⟩

omit [Algebra.IsCentral F A] in
/-- If the point of index `j` lies in the twisted norm fibre of `δ'`, and the class of `j`
meets the twisted norm fibre of `δ`, then the two fibres have the same indices. -/
theorem divisionFibreIndices_eq_of_mem (δ δ' : Aˣ) {m : ℕ} (r : Fin m → Γ) (j : Fin m)
    (hj' : (s).twistedNorm (coord (r j : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) δ'))
    (hj : j ∈ divisionFibreIndices D δ r) :
    divisionFibreIndices D δ' r = divisionFibreIndices D δ r := by
  obtain ⟨y, -, hny, g, hg, hgy⟩ := (mem_divisionFibreIndices_iff' D δ r j).mp hj
  have hgy' : twistedConj θN g (r j : Nd) = y := hgy
  have hback : twistedConj θN g⁻¹ y = (r j : Nd) := by
    rw [← hgy', twistedConj_mul, mul_inv_cancel, twistedConj_one]
  have hθΓ : ∀ h ∈ Γ, θN h ∈ Γ := fun h hh =>
    (divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff D h).mpr hh
  ext i
  rw [mem_divisionFibreIndices_iff', mem_divisionFibreIndices_iff']
  constructor
  · intro h
    rw [← hj'] at h
    obtain ⟨y₂, hy₂, hn₂, hc₂⟩ := exists_twistedConjugate_norm_eq_twistedConj Γ θN hθΓ
      (fun x : Nd => (s).twistedNorm (coord x.val)) (fun g : Nd => coord g.val)
      (twistedNorm_coord_twistedConj D) hg h
    refine ⟨y₂, hy₂, ?_, hc₂⟩
    change (s).twistedNorm (coord y₂.val) =
      (s).twistedNorm (coord (twistedConj θN g (r j : Nd)).val) at hn₂
    rw [hn₂, hgy', hny]
  · intro h
    rw [← hny] at h
    obtain ⟨y₂, hy₂, hn₂, hc₂⟩ := exists_twistedConjugate_norm_eq_twistedConj Γ θN hθΓ
      (fun x : Nd => (s).twistedNorm (coord x.val)) (fun g : Nd => coord g.val)
      (twistedNorm_coord_twistedConj D) ((rationalNormOneSubgroup F Gd).inv_mem hg) h
    refine ⟨y₂, hy₂, ?_, hc₂⟩
    change (s).twistedNorm (coord y₂.val) =
      (s).twistedNorm (coord (twistedConj θN g⁻¹ y).val) at hn₂
    rw [hn₂, hback, hj']

/-- **The least indices of the twisted norm fibres of a family of rational norm-one points.**
For a family `r` of rational norm-one points and units `δ k`, the indices `k` that belong to
the set `divisionFibreIndices D (δ k) r` of indices of the twisted norm fibre of `δ k` and are
its least element. When each `r k` lies in the twisted norm fibre of `δ k`, the fibre index
sets of these least indices partition all indices. -/
noncomputable def divisionFibreRepresentatives {m : ℕ} (δ : Fin m → Aˣ) (r : Fin m → Γ) :
    Finset (Fin m) :=
  Finset.univ.filter fun k => k ∈ divisionFibreIndices D (δ k) r ∧
    ∀ j ∈ divisionFibreIndices D (δ k) r, k ≤ j

omit [Algebra.IsCentral F A] in
/-- If each point `r k` lies in the twisted norm fibre of `δ k`, a sum over all indices is
the sum over `divisionFibreRepresentatives D δ r` of the sums over the fibre indices. -/
theorem sum_eq_sum_divisionFibreRepresentatives {m : ℕ} (δ : Fin m → Aˣ) (r : Fin m → Γ)
    (hδ : ∀ k, (s).twistedNorm (coord (r k : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) (δ k)))
    {M : Type*} [AddCommMonoid M] (a : Fin m → M) :
    ∑ j, a j = ∑ k ∈ divisionFibreRepresentatives D δ r,
      ∑ j ∈ divisionFibreIndices D (δ k) r, a j :=
  sum_eq_sum_leastIndices (fun k => divisionFibreIndices D (δ k) r)
    (fun k => self_mem_divisionFibreIndices D (δ k) r k (hδ k))
    (fun j k hj => divisionFibreIndices_eq_of_mem D (δ k) (δ j) r j (hδ j) hj) a

variable (μG : Measure (normOneSubgroup F (divisionGroup (E := F) (A := A))))
  [μG.IsMulLeftInvariant] (f : normOneSubgroup F (divisionGroup (E := F) (A := A)) → ℂ)

/-- **The twisted geometric expansion by regular norm fibres.** Let `r` be the contributing
rational twisted classes of a test `f` on the norm-one division group, with geometric
expansion of value `t`. Let `δ k` be units with regular twisted norm such that `r k` lies in
the twisted norm fibre of `δ k`, and assume that on each of these fibres the real sign
translation at some real place of the fixed field preserves the fibre orbital integrals. Then
the class weights of each fibre have finite support, and `t` is the sum over the least fibre
indices `k` of the volume of `(Γ ∩ C_k) \ C_k` times half the total class weight of the
fibre of `δ k`, where `C_k` is the fibre centralizer. -/
theorem simpleTraceGeometricExpansion_eq_sum_fibre_half (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (t : ℂ) (r : ContributingTwistedClasses Γ θN f)
    (hexp : SimpleTraceGeometricExpansion Γ θN μG f t r.representative)
    (δ : Fin r.count → Aˣ) [∀ k, Fact (IsRegular F A (D.involution.twistedNorm (δ k)))]
    (hδ : ∀ k, (s).twistedNorm (coord (r.representative k : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) (δ k)))
    [∀ j, MeasurableSpace (LeftQuotient (twistedCentralizer θN (r.representative j : Nd)))]
    [∀ j, BorelSpace (LeftQuotient (twistedCentralizer θN (r.representative j : Nd)))]
    [∀ j, MeasurableSpace (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
      (twistedCentralizer θN (r.representative j : Nd))))]
    [∀ j, BorelSpace (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
      (twistedCentralizer θN (r.representative j : Nd))))]
    (μCj : ∀ j, Measure (twistedCentralizer θN (r.representative j : Nd)))
    [∀ j, (μCj j).IsMulRightInvariant] [∀ j, IsFiniteMeasureOnCompacts (μCj j)]
    [∀ j, (μCj j).IsOpenPosMeasure]
    (νC : ∀ j, Measure (LeftQuotient (twistedCentralizer θN (r.representative j : Nd))))
    (νD : ∀ j, Measure (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
      (twistedCentralizer θN (r.representative j : Nd)))))
    (hνC : ∀ j, IsCompatible (twistedCentralizer θN (r.representative j : Nd)) μG (μCj j)
      (νC j))
    (hνD : ∀ j, IsCompatible ((rationalNormOneSubgroup F Gd).subgroupOf
      (twistedCentralizer θN (r.representative j : Nd))) (μCj j) Measure.count (νD j))
    (μC : ∀ k, Measure (divisionNormOneFibreCentralizer D (δ k)))
    [∀ k, (μC k).IsHaarMeasure] [∀ k, (μC k).Regular] [∀ k, (μC k).IsMulRightInvariant]
    (ν : ∀ k, Measure (LeftQuotient (divisionNormOneFibreCentralizer D (δ k))))
    (hν : ∀ k, IsCompatible (divisionNormOneFibreCentralizer D (δ k)) μG (μC k) (ν k))
    (νΓ : ∀ k, Measure (LeftQuotient
      ((rationalNormOneSubgroup F Gd).subgroupOf (divisionNormOneFibreCentralizer D (δ k)))))
    (hνΓ : ∀ k, IsCompatible
      ((rationalNormOneSubgroup F Gd).subgroupOf (divisionNormOneFibreCentralizer D (δ k)))
      (μC k) Measure.count (νΓ k))
    (hsign : ∀ k, ∃ w : NumberField.InfinitePlace (regularNormFixedField σ (δ k)), w.IsReal ∧
      ∀ (x : Nd) (hx : (s).twistedNorm (coord x.val) =
          (s).twistedNorm (baseChangeUnit (Adeles E) (δ k))),
        divisionNormOneFibreOrbitalIntegral D (δ k) (ν k) f
            (divisionRegularNormSignUnit D (δ k) w * x)
            (divisionRegularNormSignUnit_mul_twistedNorm D (δ k) w x hx) =
          divisionNormOneFibreOrbitalIntegral D (δ k) (ν k) f x hx) :
    (∀ k, (Function.support (divisionNormOneFibreClassWeight D (δ k) (ν k) f)).Finite) ∧
      t = ∑ k ∈ divisionFibreRepresentatives D δ r.representative,
        ((νΓ k Set.univ).toReal : ℂ) *
          ((∑ᶠ q, divisionNormOneFibreClassWeight D (δ k) (ν k) f q) / 2) := by
  classical
  have hsum : ∀ k, ∃ S : Finset (QuadraticIdeleNormClass (regularNormFixedField σ (δ k))
      (D.toSecondKindInvolution.involution.normCentralizer (δ k))),
      (∀ q, q ∈ S ↔ divisionNormOneFibreClassWeight D (δ k) (ν k) f q ≠ 0) ∧
      ∑ j ∈ divisionFibreIndices D (δ k) r.representative,
          twistedOrbitalTerm Γ θN (r.representative j : Nd) (νC j) (νD j) f =
        ((νΓ k Set.univ).toReal : ℂ) *
          ((∑ q ∈ S, divisionNormOneFibreClassWeight D (δ k) (ν k) f q) / 2) := fun k => by
    obtain ⟨w, hw, hs⟩ := hsign k
    exact exists_sum_fibre_twistedOrbitalTerm_eq_half D (δ k) μG (μC k) (ν k) (hν k) f hdiv hG
      w hw hs r.representative r.distinct r.covers μCj νC νD hνC hνD (νΓ k) (hνΓ k)
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨S, hS, -⟩ := hsum k
    exact S.finite_toSet.subset fun q hq => (hS q).mpr hq
  · obtain ⟨-, -, ht⟩ := hexp μCj νC νD hνC hνD
    rw [ht]
    change ∑ j, twistedOrbitalTerm Γ θN (r.representative j : Nd) (νC j) (νD j) f = _
    rw [sum_eq_sum_divisionFibreRepresentatives D δ r.representative hδ]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨S, hS, heq⟩ := hsum k
    rw [heq, finsum_eq_sum_of_support_subset _ (fun q hq => (hS q).mpr hq)]

end Fibre

end Langlands.Shimura.HarrisClozel
