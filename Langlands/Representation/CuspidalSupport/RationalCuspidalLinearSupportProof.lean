import Langlands.Representation.CuspidalSupport.RationalCuspidalLinearSupportStatement
import Langlands.Representation.CuspidalSupport.RationalJacquetVanishing
import Langlands.Representation.Classification.SupercuspidalContragredientAux
import Langlands.Representation.Aubert.General.RationalCuspidalCartanBound
import Langlands.Representation.Aubert.General.RationalCartanCentralSupport
import Langlands.Representation.Aubert.General.RationalPositiveCartanCoverProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof

/-! # Compactness of projected vector-valued cuspidal supports -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.AlgebraicGeometry.PointTopology Langlands.BruhatTits.SpecialCompact

namespace Langlands.CuspidalSupport.GeneralCoefficients

open GroupScheme Aubert.General Aubert.General.RationalPointFamily

universe u r v w d t

variable {R : Type r} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  {W : Type w} [AddCommGroup W] [Module R W]

/-- The proper standard tests for ordinary coinvariants hold over any
commutative coefficient ring. They require no topology. -/
theorem vanishing_iff_standard {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T)
    (hν : IsGenericCocharacter i ν) (ρ : Representation R (rationalPoints G) V) :
    HasZeroProperJacquetCoinvariants ρ ↔
      ∀ I : Finset (SimpleRoot i ν), (∃ α, α ∉ I) →
        Subsingleton (Jacquet.Coinvariants ρ (unipotent i ν I)) := by
  have := hG.smooth
  have := hi.isSplitSubtorus.mono
  have hRoots := relativeRootSystem F G hG T i hi
  let := simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν
  constructor
  · rintro hv I ⟨α, hα⟩
    obtain ⟨hp, -, hn, -⟩ :=
      RepresentedParabolic.standard_representatives_geometric_of_standardCocharacter
        i ν standardCocharacter hG hi hν I
    have hproper := standardParabolic_ne_top_of_ne_univ i ν hi.isSplitSubtorus.1
      hRoots standardCocharacter hG hi hν (I := I) (fun e => hα (e.symm ▸ Finset.mem_univ α))
    rw [← (Standard.isRepresentedBy_parabolicHom i ν (rootSet i ν I)).2] at hproper
    rw [← RepresentedParabolic.standard_unipotent_pointImage i ν I]
    exact hv _ _ _ _ hp ((range_ne_top_iff_not_isIso _ hp).mp hproper) hn
  · intro hv P U p n hp hproper hn
    let s := Plancherel.properRationalRadicalStandardization i ν parabolicDynamic
      smoothMaximalSplitTorusConjugacy hG hi hν hRoots p n hp
      ((range_ne_top_iff_not_isIso _ hp).mpr hproper) hn
    let g := s.conjugatingPoint
    have heq : (RepresentedParabolic.pointImage (n ≫ p)).map (MulAut.conj g).toMonoidHom =
        unipotent i ν s.face := by
      ext x
      rw [s.radicalPoints x]
      constructor
      · rintro ⟨y, hy, rfl⟩
        change g⁻¹ * (g * y * g⁻¹) * g ∈ _
        simpa [mul_assoc] using hy
      · exact fun hx => ⟨g⁻¹ * x * g, hx, show g * (g⁻¹ * x * g) * g⁻¹ = x by group⟩
    apply (Jacquet.coinvariants_conj_subsingleton_iff ρ _ g).mp
    rw [heq]
    exact hv s.face (not_forall.mp fun hall => s.proper (Finset.eq_univ_of_forall hall))

section Abstract

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Right invariance at an open stabilizer makes the projected nonzero locus
closed, even when the values of the function do not descend. -/
theorem isClosed_projected_orbit_support (ρ : Representation R H V) (hρ : IsSmooth ρ)
    (L : V →ₗ[R] W) (v : V) (Z : Subgroup H) [Z.Normal] :
    IsClosed ((QuotientGroup.mk : H → H ⧸ Z) '' Function.support (fun g => L (ρ g v))) := by
  obtain ⟨K, hK⟩ := hρ v
  let q := QuotientGroup.mk' Z
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro y hy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z y
  have hopen : IsOpen {h : H | g⁻¹ * h ∈ K} :=
    K.isOpen.preimage (continuous_const.mul continuous_id)
  refine ⟨q '' {h : H | g⁻¹ * h ∈ K}, ?_,
    QuotientGroup.isOpenMap_coe _ hopen, ⟨g, by simp, rfl⟩⟩
  rintro _ ⟨h, hh, rfl⟩ ⟨a, ha, he⟩
  change q a = q h at he
  apply hy
  refine ⟨a * (g⁻¹ * h)⁻¹, ?_, ?_⟩
  · have hfix : ρ (g⁻¹ * h)⁻¹ v = v := hK ⟨_, K.inv_mem hh⟩
    change L (ρ (a * (g⁻¹ * h)⁻¹) v) ≠ 0
    rw [map_mul, Module.End.mul_apply, hfix]
    exact ha
  · change q (a * (g⁻¹ * h)⁻¹) = q g
    rw [map_mul, he, map_inv, map_mul, map_inv]
    group

/-- The Cartan pairing bound can be made uniform over two compact sets of
translates by taking finite coset covers on the two sides. -/
theorem compact_translate_pairing_bound
    {Δ : Type d} [Fintype Δ] {X : Type t} [AddCommGroup X]
    {M N : Finset Δ → Subgroup H} {C : Finset Δ → Set H}
    {e : Multiplicative X →* H} {pair : Δ → X →+ ℤ} {D : Set H}
    (hM : IsCartanLatticeModel M N C e pair D) (htop : M Finset.univ = ⊤)
    (ρ : Representation R H V) (hρ : IsSmooth ρ)
    (hv : ∀ I : Finset Δ, I ≠ Finset.univ → Subsingleton (Jacquet.Coinvariants ρ (N I)))
    (L : V →ₗ[R] W) (J : OpenSubgroup H) (hL : ∀ j ∈ J, ∀ x, L (ρ j x) = L x)
    (v : V) {S T : Set H} (hS : IsCompact S) (hT : IsCompact T) :
    ∃ B : ℤ, ∀ a ∈ S, ∀ b ∈ T, ∀ x : X, (∀ β, 0 ≤ pair β x) → ∀ f ∈ D,
      L (ρ (a * e (.ofAdd x) * f * b) v) ≠ 0 → ∀ β, pair β x ≤ B := by
  classical
  obtain ⟨K, hK⟩ := hρ v
  obtain ⟨A, hA⟩ := JacquetCartanDatum.exists_finset_inv_mul_mem (hS.image continuous_inv) J
  obtain ⟨B, hB⟩ := JacquetCartanDatum.exists_finset_inv_mul_mem hT K
  have hb : ∀ p : A × B, ∃ n : ℤ, ∀ x : X, (∀ β, 0 ≤ pair β x) → ∀ f ∈ D,
      L (ρ (p.1.val)⁻¹ (ρ (e (.ofAdd x) * f) (ρ p.2.val v))) ≠ 0 →
        ∀ β, pair β x ≤ n := by
    intro p
    let a := p.1.val
    let J' : OpenSubgroup H :=
      ⟨J.toSubgroup.comap (MulAut.conj a⁻¹).toMonoidHom,
        J.isOpen.preimage ((continuous_const.mul continuous_id).mul continuous_const)⟩
    have hL' : ∀ j ∈ J', ∀ x, L (ρ a⁻¹ (ρ j x)) = L (ρ a⁻¹ x) := by
      intro j hj x
      have h := hL (a⁻¹ * j * (a⁻¹)⁻¹) hj (ρ a⁻¹ x)
      simpa only [map_mul, Module.End.mul_apply, Representation.inv_self_apply] using h
    exact hM.exists_coefficient_pairing_bound htop ρ J' (L.comp (ρ a⁻¹)) hL' (ρ p.2.val v)
      (fun I hI => (Jacquet.mk_eq_zero ρ (N I) _).mp ((hv I hI).elim _ _))
  choose n hn using hb
  obtain ⟨m, hm⟩ := (Set.finite_range n).bddAbove
  refine ⟨m, fun a ha b hb x hx f hf hne β => ?_⟩
  obtain ⟨c, hc, hca⟩ := hA a⁻¹ ⟨a, ha, rfl⟩
  obtain ⟨d, hd, hdb⟩ := hB b hb
  let p : A × B := (⟨c, hc⟩, ⟨d, hd⟩)
  refine (hn p x hx f hf ?_ β).trans (hm ⟨p, rfl⟩)
  have hfix : ρ (d⁻¹ * b) v = v := hK ⟨_, hdb⟩
  have he : ρ d v = ρ b v := by
    conv_lhs => rw [← hfix]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have he' : ∀ z, L (ρ c⁻¹ z) = L (ρ a z) := by
    intro z
    have h := hL (c⁻¹ * a⁻¹) hca (ρ a z)
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] at h
    exact h
  change L (ρ c⁻¹ (ρ (e (.ofAdd x) * f) (ρ d v))) ≠ 0
  rw [he, he']
  simpa only [map_mul, Module.End.mul_apply] using hne

end Abstract

/-- Ordinary standard tests and compact projected support for invariant
linear maps on a smooth representation of a reductive rational point group. -/
theorem rationalCuspidalLinearSupport : RationalCuspidalLinearSupportStatement.{u, r, v, w} := by
  intro F _ _ _ _ G hG
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := pointTopology
  have := BruhatTits.localField_t2Space F
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  intro R _ V _ _ ρ hρ
  refine ⟨fun T i hi ν hν => vanishing_iff_standard hG i hi ν hν ρ, ?_⟩
  intro hv W _ _ L J hL v
  obtain ⟨T, i, ν, hi, hν⟩ := exists_maximalSplitTorus_genericCocharacter hG
  have := hi.isSplitSubtorus.mono
  have hRoots := relativeRootSystem F G hG T i hi
  let := simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν
  obtain ⟨D, x, Z, j, s, -, hrep, hsj, hchar, -, hprops, -, -, hcomp, -, -, hbasis⟩ :=
    jointSpecialCompactBasisExistence F G hG T i hi ν hν
  obtain ⟨F₀, hF₀⟩ := rationalPositiveCartanCover F G T i ν D x Z j s hchar hrep hsj hcomp
  let K := D.specialCompactSubgroup x
  have hK : IsCompact (K : Set (rationalPoints G)) := hprops.2.1.1
  let S : Set (rationalPoints G) := Subtype.val '' (F₀ : Set (centralizerPoints i))
  have hS : S.Finite := F₀.finite_toSet.image _
  have hcentral : S ⊆ centralizerPoints i := by
    rintro _ ⟨f, _, rfl⟩
    exact f.property
  have hexists : ∀ I : Finset (SimpleRoot i ν),
      ∃ ζ, IsStandardCocharacter i ν (rootSet i ν I) ζ := fun I =>
    (standardCocharacter F G hG T i hi ν hν _ (rootSet_subset i ν I)).1
  have hM := isCartanLatticeModel_dominantUniformizer i ν hi
    (hRoots.finite_simpleRelativeRoots i hi.isSplitSubtorus.1 ν) hexists hbasis hS hcentral
  have hstd := (vanishing_iff_standard hG i hi ν hν ρ).mp hv
  obtain ⟨B, hB⟩ := compact_translate_pairing_bound hM
    (levi_univ_eq_top i ν standardCocharacter hG hi hν) ρ hρ
    (fun I hI => hstd I (not_forall.mp fun hall => hI (Finset.eq_univ_of_forall hall)))
    L J hL v hK hK
  let q := QuotientGroup.mk' (Subgroup.center (rationalPoints G))
  have hq : Continuous q := QuotientGroup.continuous_mk
  let box : Set (cocharacterLattice T) :=
    {y | ∀ β, 0 ≤ simpleRootPairing i ν β y ∧ simpleRootPairing i ν β y ≤ B}
  let E := (fun y => q (uniformizerPowers i (.ofAdd y))) '' box
  have hE : E.Finite := (cartanDetectionModulo_center i ν hi.isSplitSubtorus.1 hν
    (fun _ hα => hRoots.neg_mem_relativeRoots i hi.isSplitSubtorus.1 hα)).finite_bounded_image 0 B
  have hc := (((hK.image hq).mul (hS.image q).isCompact).mul hE.isCompact).mul (hK.image hq)
  refine hc.of_isClosed_subset (isClosed_projected_orbit_support ρ hρ L v _) ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨k₁, k₂, f, a, hk₁, hk₂, hf, ha, hrep⟩ := hF₀ g
  obtain ⟨y, rfl, hy⟩ := exists_cocharacter_of_mem_CAplus i ν ha
  change g = k₁ * (f : rationalPoints G) * uniformizerPowers i (.ofAdd y) * k₂ at hrep
  have hyT : uniformizerPowers i (.ofAdd y) ∈ torusPoints i :=
    (mem_torusPoints i _).mpr ⟨CocharacterUniformizer.latticeSection F T (.ofAdd y), rfl⟩
  have hcomm : (f : rationalPoints G) * uniformizerPowers i (.ofAdd y) =
      uniformizerPowers i (.ofAdd y) * (f : rationalPoints G) :=
    (centralizerPoints_le_pointCentralizer i f.property _ hyT).symm
  have hne : L (ρ (k₁ * uniformizerPowers i (.ofAdd y) * (f : rationalPoints G) * k₂) v) ≠ 0 := by
    rw [mul_assoc k₁, ← hcomm, ← mul_assoc, ← hrep]
    exact hg
  have hu := hB k₁ hk₁ k₂ hk₂ y hy f ⟨f, hf, rfl⟩ hne
  have hybox : y ∈ box := fun β => ⟨hy β, hu β⟩
  change q g ∈ _
  rw [hrep, map_mul, map_mul, map_mul]
  exact Set.mem_mul.mpr ⟨_, Set.mem_mul.mpr ⟨_, Set.mem_mul.mpr
    ⟨_, ⟨k₁, hk₁, rfl⟩, _, ⟨f, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩,
    _, ⟨y, hybox, rfl⟩, rfl⟩, _, ⟨k₂, hk₂, rfl⟩, rfl⟩

end Langlands.CuspidalSupport.GeneralCoefficients
