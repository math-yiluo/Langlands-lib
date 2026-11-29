import Langlands.Geometry.Building.KPMoyPrasadUnramifiedCongruenceProof
import Langlands.BruhatTits.IntegralModels.UnramifiedSingletonRadicalGeneration
import Langlands.BruhatTits.IntegralModels.UnramifiedZeroFixerConnected
import Langlands.GroupScheme.Reductive.UnipotentRadicalExistenceProof
import Langlands.GroupScheme.Unipotent.PrimePowerPoints
import Langlands.GroupScheme.IntegralModel.CongruencePowers
import Langlands.Geometry.Building.TorusFiltration.PositiveUnipotentProof

/-! # `p`-power torsion of `G(K)ᵐᶜ_{x,r}` modulo `G(K)ᵐᶜ_{x,r+1}`

For `r > 0`, every element `g` of `G(K)ᵐᶜ_{x,r}` has a `p`-power `g^{p^N}` in
`G(K)ᵐᶜ_{x,r+1}`, where `p` is the residue characteristic. The root factors of `g` reduce into
the unipotent radical of the special fibre of the depth-zero model, its torus factor reduces to
an element of `p`-power order, and the congruence tower of the depth-zero model does the rest.
The block models of multipliable roots enter through the congruence property
(`MultipliableRootBlockModelStatement`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false

namespace Langlands.BruhatTits.IntegralModels

/-- In a group, if `R` is a normal subgroup of `p`-power torsion elements, then any product
`a z b` with `a, b ∈ R` and `z` of `p`-power order has `p`-power order. -/
theorem exists_pow_prime_pow_mul_mul_eq_one {Γ : Type*} [Group Γ] {p : ℕ}
    (R : Subgroup Γ) [R.Normal] (hR : ∀ y ∈ R, ∃ n : ℕ, y ^ (p ^ n) = 1)
    {a z b : Γ} (ha : a ∈ R) (hb : b ∈ R) {m : ℕ} (hz : z ^ (p ^ m) = 1) :
    ∃ N : ℕ, (a * z * b) ^ (p ^ N) = 1 := by
  have hq : ((a * z * b : Γ) : Γ ⧸ R) ^ (p ^ m) = 1 := by
    have ha' : ((a : Γ) : Γ ⧸ R) = 1 := (QuotientGroup.eq_one_iff a).mpr ha
    have hb' : ((b : Γ) : Γ ⧸ R) = 1 := (QuotientGroup.eq_one_iff b).mpr hb
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, ha', hb', one_mul, mul_one,
      ← QuotientGroup.mk_pow, hz, QuotientGroup.mk_one]
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
  obtain ⟨n, hn⟩ := hR _ hq
  exact ⟨m + n, by rw [pow_add, pow_mul, hn]⟩

/-- If the structure morphism of an integral model is geometrically connected, then the
special fibre of the model is connected. -/
theorem connectedSpace_specialFibre_of_geometricallyConnected {R K : Type u} [CommRing R]
    [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (N : IntegralModel R K G)
    [GeometricallyConnected N.group.X.hom] : ConnectedSpace N.specialFibre.X.left :=
  GeometricallyConnected.geometrically_connectedSpace (f := N.group.X.hom)
    (IntegralModel.residueBaseMap R) (CategoryTheory.Limits.pullback.fst _ _)
    (CategoryTheory.Limits.pullback.snd _ _) (CategoryTheory.IsPullback.of_hasPullback _ _)

section Radical

variable {k : Type u} [Field k] {G U : GroupScheme (Spec (CommRingCat.of k))}
  {iU : U ⟶ G}

/-- The rational points of a unipotent radical form a normal subgroup of the rational points. -/
theorem IsUnipotentRadical.range_normal (hU : IsUnipotentRadical iU) :
    (rationalPoints.map iU).range.Normal := by
  constructor
  rintro _ ⟨u, rfl⟩ c
  obtain ⟨v, hv⟩ := hU.isNormal (Over.mk (𝟙 _)) c (rationalPoints.map iU u) trivial ⟨u, rfl⟩
  exact ⟨v, hv⟩

/-- Over a perfect field of characteristic `p`, the rational points of a unipotent radical
have `p`-power order. -/
theorem IsUnipotentRadical.exists_pow_prime_pow_eq_one [PerfectField k] {p : ℕ}
    [Fact p.Prime] [CharP k p] [IsAffineHom G.X.hom] (hU : IsUnipotentRadical iU) :
    ∀ y ∈ (rationalPoints.map iU).range, ∃ n : ℕ, y ^ (p ^ n) = 1 := by
  rintro _ ⟨u, rfl⟩
  have : Smooth U.X.hom := hU.smooth
  have : IsClosedImmersion iU.hom.hom.left := hU.isClosedSubgroup
  have : IsAffineHom U.X.hom := by
    rw [← Over.w iU.hom.hom]
    infer_instance
  obtain ⟨n, hn⟩ := IsUnipotent.exists_pow_prime_pow_eq_one (p := p) hU.isUnipotent u
  exact ⟨n, by rw [← map_pow, hn, map_one]⟩

end Radical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

/-- The residue characteristic of the maximal unramified integers is prime. -/
theorem fixedFieldResidueChar_prime :
    (ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F))).Prime := by
  let : Algebra 𝓀[F] (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (residueToFixedField F).toAlgebra
  rw [← Algebra.ringChar_eq 𝓀[F] (IsLocalRing.ResidueField (fixedFieldIntegers F))]
  exact CharP.prime_ringChar 𝓀[F]

/-- A smooth model with connected fibres has geometrically connected fibres. -/
theorem geometricallyConnected_of_hasConnectedFibres
    {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))}
    (N : IntegralModel R K G) [Smooth N.group.X.hom]
    (h : N.HasConnectedFibres) : GeometricallyConnected N.group.X.hom := by
  apply (GeometricallyConnected.iff_geometricallyConnected_fiber _).mpr
  intro s
  let G' := RelativeIdentityComponent.residueFiber N.group s
  let : ConnectedSpace G'.X.left := h s
  let : Smooth G'.X.hom :=
    inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.snd N.group.X.hom
      ((Spec (CommRingCat.of R)).fromSpecResidueField s)))
  let : IsAffineHom G'.X.hom :=
    inferInstanceAs (IsAffineHom (CategoryTheory.Limits.pullback.snd N.group.X.hom
      ((Spec (CommRingCat.of R)).fromSpecResidueField s)))
  exact G'.geometricallyConnected_of_connected

set_option maxHeartbeats 1600000 in
/-- **`p`-power torsion modulo one unit of depth.** For `r > 0` every element `g` of
`G(K)ᵐᶜ_{x,r}` has a power `g^{p^N}`, `p` the residue characteristic, in
`G(K)ᵐᶜ_{x,r+1}`. -/
theorem exists_pow_mem_minimalCongruentMoyPrasad_add_one
    (hmult : MultipliableRootBlockModelStatement.{u})
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) {r : ℝ≥0} (hr : 0 < r) {g : rationalPoints H}
    (hg : g ∈ B.minimalCongruentMoyPrasad hT x r) :
    ∃ N : ℕ, g ^ (ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F)) ^ N) ∈
      B.minimalCongruentMoyPrasad hT x (r + 1) := by
  classical
  let κ := IsLocalRing.ResidueField (fixedFieldIntegers F)
  let p := ringChar κ
  have : Fact p.Prime := ⟨fixedFieldResidueChar_prime⟩
  have : CharP κ p := ringChar.charP κ
  have : IsAlgClosed κ := (fixedFieldResidueIsAlgClosure F).isAlgClosed
  have hpm : (p : fixedFieldIntegers F) ∈ IsLocalRing.maximalIdeal (fixedFieldIntegers F) :=
    IntegralModel.residueChar_mem_maximalIdeal
  have hT2 := unramifiedMoyPrasadCongruence_of_multipliableBlocks hmult
  -- the depth-zero model of `x`
  let E₀ := UnramifiedZeroDatum.ofConnectedReductive H B.isConnectedReductive
  let E := UnramifiedZeroDatum.withApartmentTorus B E₀
  have hrep : (torusCentralizer B.i).IsRepresentedBy E.i :=
    UnramifiedZeroDatum.withApartmentTorus_isRepresentedBy B E₀
  have hne : ({x} : Set B.Apartment).Nonempty := Set.singleton_nonempty x
  have hb : ∀ f : B.Apartment →ᵃ[ℝ] ℝ, BddAbove (f '' {x}) := by
    intro f
    simpa only [Set.image_singleton] using (bddAbove_singleton : BddAbove {f x})
  obtain ⟨D, -, hD⟩ := exists_unramifiedParahoricModel_of_torusInputs
    unramifiedTorusIwahoriModel unramifiedTorusConnectedBound B E 1 {x} hne hb
  let N₀ := D.neutral
  have hz : N₀.integralPoints = E.zeroPoints ⊓ B.pointwiseFixer (B.apartmentMap '' {x}) := by
    rw [hD]
    simp only [one_smul]
  have hfix : E.zeroPoints ⊓ B.pointwiseFixer (B.apartmentMap '' {x}) =
      B.minimalCongruentMoyPrasad hT x 0 := by
    rw [B.minimalCongruentMoyPrasad_zero hT x,
      ← E.zeroPoints_inf_fixer_eq_moyPrasad_of_sharpComparison B
        unramifiedZeroFixerSharpComparison hT x]
    change E.zeroPoints ⊓ B.apartment.pointwiseFixer (B.apartment.apartmentMap '' {x}) = _
    rw [Set.image_singleton, B.apartment.pointwiseFixer_singleton]
  have hpts0 : N₀.integralPoints = B.minimalCongruentMoyPrasad hT x 0 := hz.trans hfix
  have hs : N₀.IsSmooth := D.neutral_smooth
  have : Smooth N₀.group.X.hom := hs
  have : GeometricallyConnected N₀.group.X.hom :=
    geometricallyConnected_of_hasConnectedFibres N₀
      (unramifiedSingletonZeroFixer_hasConnectedFibres B E N₀ hs x hz)
  have : ConnectedSpace N₀.specialFibre.X.left :=
    connectedSpace_specialFibre_of_geometricallyConnected N₀
  have : Smooth N₀.specialFibre.X.hom :=
    inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.snd N₀.group.X.hom
      (IntegralModel.residueBaseMap (fixedFieldIntegers F))))
  have : IsAffineHom N₀.specialFibre.X.hom :=
    inferInstanceAs (IsAffineHom (CategoryTheory.Limits.pullback.snd N₀.group.X.hom
      (IntegralModel.residueBaseMap (fixedFieldIntegers F))))
  -- its unipotent radical
  obtain ⟨U, iU, hU⟩ := unipotentRadicalExistence κ N₀.specialFibre
  have hgen := unramifiedSingletonRadicalRootCentralizerGeneration F H B E x N₀ hs hz U iU hU
  let Rs : Subgroup (rationalPoints N₀.specialFibre) := (rationalPoints.map iU).range
  have : Rs.Normal := IsUnipotentRadical.range_normal hU
  have hRp : ∀ y ∈ Rs, ∃ n : ℕ, y ^ (p ^ n) = 1 :=
    IsUnipotentRadical.exists_pow_prime_pow_eq_one hU
  let Bs := N₀.specialFibreSubgroupPoints Rs
  have hgen' : Bs = (Bs ⊓ (rationalPoints.map B.centralizer.j).range) ⊔
      ⨆ a : relativeRoots B.i, B.apartment.rootFixerPlus a {x} := hgen
  have hrootB : ∀ a : relativeRoots B.i, B.apartment.rootFixerPlus a {x} ≤ Bs := fun a => by
    rw [hgen']
    exact le_sup_of_le_right (le_iSup (fun a : relativeRoots B.i =>
      B.apartment.rootFixerPlus a {x}) a)
  have hspanB : ∀ ν' : cocharacterLattice B.S,
      B.rootFiltrationSpan x (positiveRelativeRoots B.i ν') r ≤ Bs := by
    intro ν'
    refine iSup₂_le fun b hb => ?_
    have h1 : B.apartment.filtration x b r ≤ B.apartment.rootFixerPlus b {x} := by
      rw [KPApartmentData.rootFixerPlus_singleton]
      exact B.apartment.filtration_le_filtrationPlus x b (by exact_mod_cast hr)
    exact h1.trans (hrootB ⟨b, hb.1⟩)
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨mu, hmu⟩ := B.isMaximalSplitTorus.1.1.exists_genericCocharacter B.i
  have hg' : g ∈ (B.minimalCongruentMoyPrasad hT x r : Set (rationalPoints H)) := hg
  rw [B.minimalCongruentMoyPrasad_eq_negative_image_positive hT x r hr mu hmu] at hg'
  obtain ⟨_, ⟨n, hn, z, hz', rfl⟩, q, hq, rfl⟩ := hg'
  obtain ⟨yn, hyn, hynp⟩ := hspanB (-mu) hn
  obtain ⟨yq, hyq, hyqp⟩ := hspanB mu hq
  obtain ⟨MT, hMTs, hMTu, hMTpts⟩ := exists_minimalCongruentTorusFactorModel_unipotent B hT E hrep hr
  have hz'' : z ∈ MT.integralPoints.map (rationalPoints.map E.i) := by
    rw [hMTpts]
    exact hz'
  obtain ⟨_, ⟨ys, rfl⟩, rfl⟩ := hz''
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  obtain ⟨ψ⟩ := hext _ _ E.i MT N₀ hMTs fun t ht => by
    rw [hpts0]
    have h1 : rationalPoints.map E.i t ∈
        B.torusImageWith (B.minimalCongruentTorusFiltration hT) r := by
      rw [← hMTpts]
      exact ⟨t, ht, rfl⟩
    exact minimalCongruentMoyPrasad_antitone B hT x (zero_le : (0 : ℝ≥0) ≤ r)
      (B.torusImageWith_le_moyPrasadWith _ x r h1)
  let yz := rationalPoints.map ψ.hom ys
  have hyz : N₀.integralPointMap yz = rationalPoints.map E.i (MT.integralPointMap ys) :=
    ψ.integralPointMap_naturality ys
  have : IsAffineHom MT.specialFibre.X.hom :=
    inferInstanceAs (IsAffineHom (CategoryTheory.Limits.pullback.snd MT.group.X.hom
      (IntegralModel.residueBaseMap (fixedFieldIntegers F))))
  have : LocallyOfFiniteType MT.specialFibre.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd MT.group.X.hom
      (IntegralModel.residueBaseMap (fixedFieldIntegers F))))
  obtain ⟨m, hm⟩ := IsUnipotent.exists_pow_prime_pow_eq_one (p := p) hMTu (MT.reduction ys)
  have hzred : N₀.reduction yz ^ (p ^ m) = 1 := by
    rw [ψ.reduction_naturality, ← map_pow, hm, map_one]
  obtain ⟨N1, hN1⟩ := exists_pow_prime_pow_mul_mul_eq_one Rs hRp hyn hyq hzred
  let y := yn * yz * yq
  have hy : N₀.integralPointMap y =
      n * rationalPoints.map E.i (MT.integralPointMap ys) * q := by
    simp only [y, map_mul, hynp, hyz, hyqp]
  have hred : N₀.reduction y = N₀.reduction yn * N₀.reduction yz * N₀.reduction yq := by
    simp only [y, map_mul]
  rw [← hred] at hN1
  have hc1 : (n * rationalPoints.map E.i (MT.integralPointMap ys) * q) ^ (p ^ N1) ∈
      N₀.congruenceSubgroupAt 1 := by
    rw [N₀.congruenceSubgroupAt_one]
    refine ⟨y ^ (p ^ N1), ?_, by rw [map_pow, hy]⟩
    change N₀.reduction (y ^ (p ^ N1)) = 1
    rw [map_pow]
    exact hN1
  have hcc := N₀.pow_pow_mem_congruenceSubgroupAt 1 p hpm hc1 ⌈r⌉₊
  rw [hT2 F H B hT x 0 N₀ hs hpts0] at hcc
  refine ⟨N1 + ⌈r⌉₊, ?_⟩
  rw [pow_add, pow_mul]
  refine minimalCongruentMoyPrasad_antitone B hT x ?_ hcc
  have hceil : r ≤ (⌈r⌉₊ : ℝ≥0) := Nat.le_ceil r
  simp only [PNat.mk_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one, zero_add]
  rw [add_comm (1 : ℝ≥0)]
  exact add_le_add hceil le_rfl

end Langlands.BruhatTits.IntegralModels
