import Langlands.Endoscopy.Weighted.LeviHeight
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityProof
import Langlands.GroupScheme.Rational.TorusSplitPart
import Langlands.GroupScheme.Torus.LargestSplitGaloisFixed
import Langlands.GroupScheme.Rational.CharacterBaseChange
import Langlands.GroupScheme.Rational.FiniteFieldMaximalTorusTransporterReduction
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.GroupScheme.Rational.CentralCocharacterDescent
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.SplitComponent.AffineTargetBridge
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.GaloisCharacterFunctor
import Langlands.GroupScheme.Rational.SplitComponentCharacterTrace
import Langlands.GroupScheme.Rational.FixedSubtorusReflections
import Langlands.GroupScheme.Descent.ClosedSubgroups
import Langlands.GroupScheme.Torus.SplittingAssembly
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.RingTheory.Flat.Equalizer

/-! # Rational character heights identify the fixed real Levi flat

This module proves `LeviHeightStatement`: evaluation of a fixed central real direction on
the restricted rational characters is a real linear bijection from `fixedFlat e ρ S` onto
the real heights `rationalCharacters M →+ ℝ`.

Surjectivity extends a real height from the rational characters to the characters of a
split component `A`, pulls it back along a factorization `A ⟶ P.torus`, and extends it
`ℚ`-linearly. Injectivity restricts weights to the largest split subtorus `S₀` of the
torus: a fixed direction vanishes on weights trivial on `S₀`, and the restrictions of the
Levi roots and of the rational characters span the rational characters of `S₀`. -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme TensorProduct
open Langlands.Endoscopy.Nonstandard Langlands.LinearAlgebra.RationalSpan
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

namespace LeviHeightProof

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ### Linear algebra -/

/-- A `ℚ`-linear functional on a rationalized lattice is zero once it vanishes on the
lattice. -/
theorem eq_zero_of_ratMap {X : Type*} [AddCommGroup X] (φ : ℚ ⊗[ℤ] X →ₗ[ℚ] ℝ)
    (h : ∀ x, φ (ratMap X x) = 0) : φ = 0 := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro q x
  have hq : q ⊗ₜ[ℤ] x = q • ((1 : ℚ) ⊗ₜ[ℤ] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hq, map_smul, LinearMap.zero_apply]
  have hx := h x
  simp only [ratMap, TensorProduct.mk_apply] at hx
  rw [hx, smul_zero]

/-! ### The pinned torus over the separable closure -/

section Setup

variable {F : Type u} [Field F] {D : BasedDatum} {S : Set D.I}
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
  (P : GaloisPinningData F (SeparableClosure F) M)
  (L : LeviCoordinates P.toSplitPinning D S)

/-- The lattice coordinates of a restricted rational character are the base change of its
restriction to the torus. -/
theorem weight_restrict (χ : rationalCharacters M) :
    L.weight (LeviHeight.restrict P L χ) =
      characterLattice.baseChange (algebraBaseMap F (SeparableClosure F)) P.torus
        (characterRestrict P.inclusion χ) :=
  L.weight.apply_symm_apply _

variable [LocallyOfFiniteType M.X.hom]

/-- The ordinary Galois action on the root datum acts on weights through the Galois
representation on the characters of the torus. -/
theorem galoisAction_weightEquiv (σ : Gal(SeparableClosure F/F))
    (χ : characterLattice P.toSplitPinning.torus) :
    (P.galoisAction σ).weightEquiv χ =
      characterLattice.galoisRepresentation F (SeparableClosure F) P.torus σ χ := by
  rw [RootPairing.Equiv.weightEquiv_apply]
  exact congrArg (fun g => g χ)
    (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus_weightMap F (SeparableClosure F)
      P.inclusion P.isSplitTorus P.isMaximalTorus.2.1 P.isRootDatum σ)

instance instLocallyOfFiniteTypeBaseChange :
    LocallyOfFiniteType
      ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj M).X.hom := by
  change LocallyOfFiniteType
    (CategoryTheory.Limits.pullback.snd M.X.hom (algebraBaseMap F (SeparableClosure F)))
  infer_instance

/-- Lattice coordinates turn the prescribed action of a Galois element into the Galois
representation on characters of the torus. -/
theorem weight_rho {Γ : Type v} [Group Γ] (proj : Gal(SeparableClosure F/F) →* Γ)
    (ρ : Γ →* D.datum.Aut)
    (hGal : ∀ (σ : Gal(SeparableClosure F/F)) (χ : D.X),
      (P.galoisAction σ).weightEquiv (L.weight χ) = L.weight ((ρ (proj σ)).weightEquiv χ))
    (σ : Gal(SeparableClosure F/F)) (x : D.X) :
    L.weight ((ρ (proj σ)).weightEquiv x) =
      characterLattice.galoisRepresentation F (SeparableClosure F) P.torus σ (L.weight x) := by
  rw [← hGal, galoisAction_weightEquiv]

/-! ### Surjectivity -/

/-- Every real height on the rational characters is evaluated by a fixed central real
cocharacter: extend it to the characters of a central split torus factoring through the
torus, and pull it back along restriction to that torus. -/
theorem eval_surjective {Γ : Type v} [Group Γ] (proj : Gal(SeparableClosure F/F) →* Γ)
    (hproj : Function.Surjective proj) (ρ : Γ →* D.datum.Aut)
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D)
    (hGal : ∀ (σ : Gal(SeparableClosure F/F)) (χ : D.X),
      (P.galoisAction σ).weightEquiv (L.weight χ) = L.weight ((ρ (proj σ)).weightEquiv χ))
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ M)
    (hA : IsSplitTorus A.toGrp) (hacentral : IsCentral a)
    (hinj : Function.Injective (characterRestrict a))
    (f : A ⟶ P.torus) (hf : CommGroupScheme.groupHom f ≫ P.inclusion = a) :
    Function.Surjective (LeviHeight.eval P L ρ e) := by
  intro y
  obtain ⟨y', hy'⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (characterRestrict a) hinj y
  let fK := (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map f
  let bcA := characterLattice.baseChangeEquiv (algebraBaseMap F (SeparableClosure F)) A hA
  let ψ₀ : D.X →+ ℝ := y'.comp (bcA.symm.toAddMonoidHom.comp
    ((Preadditive.leftComp _ fK).comp L.weight.toAddEquiv.toAddMonoidHom))
  have hψ₀ : ∀ x, ψ₀ x = y' (bcA.symm (fK ≫ L.weight x)) := fun _ => rfl
  let φ : D.XQ →ₗ[ℚ] ℝ := LinearMap.liftBaseChange ℚ ψ₀.toIntLinearMap
  have hφ : ∀ x, φ (ratMap D.X x) = ψ₀ x := fun x => by
    simp only [φ, ratMap, TensorProduct.mk_apply, LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  -- the torus restriction kills the roots of the Levi
  have hcent : IsCentral (CommGroupScheme.groupHom fK ≫ P.toSplitPinning.inclusion) := by
    have h : CommGroupScheme.groupHom fK ≫ P.toSplitPinning.inclusion =
        (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map a := by
      rw [← hf, Functor.map_comp]
      rfl
    rw [h]
    exact hacentral.baseChange _
  have hroot : ∀ i ∈ S, ψ₀ (D.datum.root i) = 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := L.index.surjective ⟨i, hi⟩
    have hi' : i = (L.index j : D.I) := by rw [hj]
    have hmem : P.toSplitPinning.rootDatum.root j ∈ relativeRoots P.toSplitPinning.inclusion := by
      change _ ∈ roots _
      rw [← P.toSplitPinning.isRootDatum.2.1]
      exact ⟨j, rfl⟩
    have hz := root_restrict_eq_zero_of_isCentral P.toSplitPinning.inclusion fK
      (IsSplitTorus.baseChange _ hA) hcent hmem
    rw [hψ₀, hi', L.root j]
    change y' (bcA.symm (fK ≫ P.toSplitPinning.rootDatum.root j)) = 0
    rw [hz, AddEquiv.map_zero, AddMonoidHom.map_zero]
  -- the torus restriction is Galois invariant
  have hinv : ∀ g x, ψ₀ ((ρ g).weightEquiv x) = ψ₀ x := by
    intro g x
    obtain ⟨σ, rfl⟩ := hproj g
    rw [hψ₀, hψ₀, weight_rho P L proj ρ hGal σ x]
    congr 2
    rw [← characterLattice.galoisRepresentation_naturality]
    obtain ⟨ξ, hξ⟩ := bcA.surjective (fK ≫ L.weight x)
    rw [← hξ, characterLattice.baseChangeEquiv_apply,
      characterLattice.galoisRepresentation_baseChange]
  -- restricted rational characters
  have hres : ∀ χ, ψ₀ (LeviHeight.restrict P L χ) = y χ := by
    intro χ
    rw [hψ₀, weight_restrict, ← characterLattice.baseChange_precomp,
      ← characterLattice.baseChangeEquiv_apply,
      AddEquiv.symm_apply_apply, ← DFunLike.congr_fun hy' χ, AddMonoidHom.comp_apply]
    · congr 1
      rw [← hf]
      rfl
    · exact hA
  have hmem : e.symm φ ∈ fixedFlat e ρ S := by
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [e.apply_symm_apply, Function.comp_apply, hφ, hroot i hi]
    · intro g x
      rw [e.apply_symm_apply]
      have h : φ.comp ((ρ g).weightEquiv.baseChange ℤ ℚ _ _).toLinearMap = φ := by
        apply TensorProduct.AlgebraTensorModule.ext
        intro q z
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.baseChange_tmul, φ,
          LinearMap.liftBaseChange_tmul]
        congr 1
        exact hinv g z
      exact LinearMap.congr_fun h x
  refine ⟨⟨e.symm φ, hmem⟩, ?_⟩
  ext χ
  change e (e.symm φ) (ratMap D.X (LeviHeight.restrict P L χ)) = y χ
  rw [e.apply_symm_apply, hφ, hres]

/-! ### Injectivity -/

omit [LocallyOfFiniteType M.X.hom] in
/-- The pinned torus is a torus over the ground field. -/
theorem isTorus_torus : IsTorus P.torus.toGrp :=
  ⟨SeparableClosure F, inferInstance, inferInstance, P.isSplitTorus⟩

/-- A fixed direction of the Levi flat vanishes on every weight whose restriction to the
largest split subtorus is trivial: the sum of the orbit of the weight under the prescribed
finite action is a Galois-fixed character trivial on the largest split subtorus, hence zero. -/
theorem eq_zero_of_restrict_eq_zero {Γ : Type v} [Group Γ] [Finite Γ]
    (proj : Gal(SeparableClosure F/F) →* Γ) (hproj : Function.Surjective proj)
    (ρ : Γ →* D.datum.Aut)
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D)
    (hGal : ∀ (σ : Gal(SeparableClosure F/F)) (χ : D.X),
      (P.galoisAction σ).weightEquiv (L.weight χ) = L.weight ((ρ (proj σ)).weightEquiv χ))
    [IsAffineHom P.torus.toGrp.X.hom] [LocallyOfFiniteType P.torus.toGrp.X.hom]
    {S₀ : CommGroupScheme (Spec (CommRingCat.of F))} (s : S₀ ⟶ P.torus)
    (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s))
    {v : V} (hv : v ∈ fixedFlat e ρ S) (z : D.X)
    (hz : (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map s ≫
      L.weight z = 0) :
    e v (ratMap D.X z) = 0 := by
  classical
  let := Fintype.ofFinite Γ
  let sK := (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map s
  have hzero : ∀ g, sK ≫ L.weight ((ρ g).weightEquiv z) = 0 := by
    intro g
    obtain ⟨σ, rfl⟩ := hproj g
    rw [weight_rho P L proj ρ hGal σ z, ← characterLattice.galoisRepresentation_naturality]
    change characterLattice.galoisRepresentation _ _ _ σ (sK ≫ L.weight z) = 0
    rw [hz, map_zero]
  let zbar : D.X := ∑ g : Γ, (ρ g).weightEquiv z
  have hfix : ∀ σ : Gal(SeparableClosure F/F),
      characterLattice.galoisRepresentation F (SeparableClosure F) P.torus σ (L.weight zbar) =
        L.weight zbar := by
    intro σ
    simp only [zbar, map_sum]
    calc ∑ g : Γ, characterLattice.galoisRepresentation F (SeparableClosure F) P.torus σ
          (L.weight ((ρ g).weightEquiv z))
        = ∑ g : Γ, L.weight ((ρ (proj σ * g)).weightEquiv z) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← weight_rho P L proj ρ hGal σ, map_mul ρ, RootPairing.Equiv.mul_eq_comp,
            RootPairing.Equiv.weightEquiv_comp_toLin]
          rfl
      _ = ∑ g : Γ, L.weight ((ρ g).weightEquiv z) :=
          Fintype.sum_equiv (Equiv.mulLeft (proj σ)) _ _ (fun _ => rfl)
  have hres : sK ≫ L.weight zbar = 0 := by
    simp only [zbar, map_sum, Preadditive.comp_sum, hzero, Finset.sum_const_zero]
  have hzbar : zbar = 0 := by
    have h := IsLargestSplitSubtorus.galoisFixed_character_eq_zero (isTorus_torus P) hs
      (L.weight zbar) hfix hres
    exact L.weight.injective (h.trans (map_zero L.weight).symm)
  have hterm : ∀ g, e v (ratMap D.X ((ρ g).weightEquiv z)) = e v (ratMap D.X z) := by
    intro g
    rw [← hv.2 g (ratMap D.X z)]
    congr 1
  have hsum : e v (ratMap D.X zbar) = (Fintype.card Γ : ℝ) * e v (ratMap D.X z) := by
    simp only [zbar, map_sum, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hzbar, map_zero, map_zero] at hsum
  have hcard : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp hsum.symm).resolve_left hcard

omit [LocallyOfFiniteType M.X.hom] in
/-- A cocharacter of a subtorus whose base change is orthogonal to the roots of the split
pinning is central in `M`. -/
theorem isCentral_of_pairing_root [Smooth M.X.hom] [ConnectedSpace M.X.left]
    {S₀ : CommGroupScheme (Spec (CommRingCat.of F))} (s : S₀ ⟶ P.torus)
    (ν : cocharacterLattice S₀)
    (hν : ∀ j : P.toSplitPinning.rootIndex,
      latticePairing _
        ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map s ≫
          P.toSplitPinning.rootDatum.root j)
        (cocharacterLattice.baseChange (algebraBaseMap F (SeparableClosure F)) S₀ ν) = 0) :
    IsCentral (CommGroupScheme.groupHom (ν ≫ s) ≫ P.inclusion) := by
  let bF := algebraBaseMap F (SeparableClosure F)
  have : IsAffineHom ((GroupScheme.baseChange bF).obj M).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd M.X.hom bF)
    infer_instance
  have : Smooth ((GroupScheme.baseChange bF).obj M).X.hom := by
    change Smooth (CategoryTheory.Limits.pullback.snd M.X.hom bF)
    infer_instance
  have : ConnectedSpace ((GroupScheme.baseChange bF).obj M).X.left :=
    M.connectedSpace_baseChange_of_smooth_affine bF
  let := GaloisCocharacterDescent.faithful_algebraPullback F (SeparableClosure F)
  apply IsCentral.of_faithful_baseChange bF
  have h := rootAnnihilatorCentrality (SeparableClosure F) _ _ P.isSplitTorus
    P.toSplitPinning.inclusion (cocharacterLattice.baseChange bF P.torus (ν ≫ s)) ?_
  · have h2 := h.comp (Gm.baseChangeIso bF).hom
    have heq : (Gm.baseChangeIso bF).hom ≫
        CommGroupScheme.groupHom (cocharacterLattice.baseChange bF P.torus (ν ≫ s)) ≫
          P.toSplitPinning.inclusion =
        (GroupScheme.baseChange bF).map (CommGroupScheme.groupHom (ν ≫ s) ≫ P.inclusion) := by
      rw [cocharacterLattice.groupHom_baseChange_dynamic, Dynamic.baseChangeCocharacter,
        Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
      rfl
    rwa [heq] at h2
  · intro α hα
    change α ∈ roots _ at hα
    rw [← P.toSplitPinning.isRootDatum.2.1] at hα
    obtain ⟨j, rfl⟩ := hα
    rw [cocharacterLattice.baseChange_comp, ← FixedSubtorusReflection.latticePairing_comp]
    exact hν j

omit [LocallyOfFiniteType M.X.hom] in
/-- Faithful restriction to a closed subgroup. -/
theorem cancel_closedSubgroup {B : Scheme.{u}} {G H K : GroupScheme B} {i : H ⟶ G}
    (hi : IsClosedSubgroup i) {f g : K ⟶ H} (h : f ≫ i = g ≫ i) : f = g := by
  have : IsClosedImmersion i.hom.hom.left := hi
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  exact (cancel_mono i.hom.hom.left).mp
    (congrArg (fun q : K ⟶ G => q.hom.hom.left) h)

/-- A cocharacter of a closed subtorus of the torus that is central in `M` and orthogonal to
the restrictions of all rational characters is trivial: it factors through the split
component, where the rational characters have finite index. -/
theorem cocharacter_eq_zero [IsAffine M.X.left]
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M}
    (ha : IsSplitComponent a) (hfin : (characterRestrict a).range.FiniteIndex)
    (f : A ⟶ P.torus) (hf : CommGroupScheme.groupHom f ≫ P.inclusion = a)
    (hinc : IsClosedSubgroup P.inclusion)
    {S₀ : CommGroupScheme (Spec (CommRingCat.of F))} (s : S₀ ⟶ P.torus)
    (hs : IsClosedSubgroup (CommGroupScheme.groupHom s))
    (ν : cocharacterLattice S₀)
    (hcent : IsCentral (CommGroupScheme.groupHom (ν ≫ s) ≫ P.inclusion))
    (hχ : ∀ χ : rationalCharacters M, latticePairing S₀
      (s ≫ rationalCharacters.equivCharacterLattice P.torus (characterRestrict P.inclusion χ))
        ν = 0) :
    ν = 0 := by
  obtain ⟨h, hh⟩ := ha.exists_comp_eq_of_isCentral (finiteType_coordinateAlgebra M)
    (CommGroupScheme.groupHom (ν ≫ s) ≫ P.inclusion) isSplitTorus_gm hcent
  have hνs : (Additive.ofMul h : cocharacterLattice A) ≫ f = ν ≫ s := by
    have h1 : CommGroupScheme.groupHom ((Additive.ofMul h : cocharacterLattice A) ≫ f) =
        CommGroupScheme.groupHom (ν ≫ s) := by
      apply cancel_closedSubgroup hinc
      rw [← hh, ← hf]
      rfl
    exact Additive.toMul.injective h1
  have hpair : ∀ χ : rationalCharacters M,
      latticePairing A (rationalCharacters.equivCharacterLattice A (characterRestrict a χ))
        (Additive.ofMul h) = 0 := by
    intro χ
    have hχ' : rationalCharacters.equivCharacterLattice A (characterRestrict a χ) =
        f ≫ rationalCharacters.equivCharacterLattice P.torus (characterRestrict P.inclusion χ) := by
      rw [← hf]
      rfl
    rw [hχ', FixedSubtorusReflection.latticePairing_comp]
    erw [hνs]
    rw [← FixedSubtorusReflection.latticePairing_comp]
    exact hχ χ
  have hzero : (Additive.ofMul h : cocharacterLattice A) = 0 := by
    apply FixedSubtorusReflection.cocharacter_ext ha.1.1.1
    intro ξ
    rw [map_zero]
    have hn := AddSubgroup.nsmul_index_mem (characterRestrict a).range
      ((rationalCharacters.equivCharacterLattice A).symm ξ)
    obtain ⟨χ, hχ⟩ := hn
    have h0 := hpair χ
    rw [hχ, map_nsmul, AddEquiv.apply_symm_apply, map_nsmul, LinearMap.smul_apply] at h0
    exact (smul_eq_zero.mp h0).resolve_left
      (by exact_mod_cast AddSubgroup.finiteIndex_iff.mp hfin)
  rw [hzero, Limits.zero_comp] at hνs
  have h2 : CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom s =
      CommGroupScheme.groupHom (0 : cocharacterLattice S₀) ≫ CommGroupScheme.groupHom s := by
    change CommGroupScheme.groupHom (ν ≫ s) = CommGroupScheme.groupHom (0 ≫ s)
    rw [← hνs, Limits.zero_comp]
  exact Additive.toMul.injective (cancel_closedSubgroup hs h2)

/-- Evaluation on rational characters is injective on the fixed real Levi flat. Over the
separable closure, the restrictions to the largest split subtorus of the roots of the Levi
and of the rational characters span the rational characters of that subtorus; the rest is
the rationalized kernel of restriction, on which fixed directions vanish. -/
theorem eval_injective {Γ : Type v} [Group Γ] [Finite Γ]
    (proj : Gal(SeparableClosure F/F) →* Γ) (hproj : Function.Surjective proj)
    (ρ : Γ →* D.datum.Aut)
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D)
    (hGal : ∀ (σ : Gal(SeparableClosure F/F)) (χ : D.X),
      (P.galoisAction σ).weightEquiv (L.weight χ) = L.weight ((ρ (proj σ)).weightEquiv χ))
    [IsAffine M.X.left] [Smooth M.X.hom] [ConnectedSpace M.X.left]
    [IsAffineHom P.torus.toGrp.X.hom] [LocallyOfFiniteType P.torus.toGrp.X.hom]
    [Module.Finite ℤ (rationalCharacters M)]
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M}
    (ha : IsSplitComponent a) (hfin : (characterRestrict a).range.FiniteIndex)
    (f : A ⟶ P.torus) (hf : CommGroupScheme.groupHom f ≫ P.inclusion = a)
    (hinc : IsClosedSubgroup P.inclusion)
    {S₀ : CommGroupScheme (Spec (CommRingCat.of F))} (s : S₀ ⟶ P.torus)
    (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s)) :
    Function.Injective (LeviHeight.eval P L ρ e) := by
  classical
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let bF := algebraBaseMap F (SeparableClosure F)
  let sK := (CommGroupScheme.baseChange bF).map s
  have hS₀ : IsSplitTorus S₀.toGrp := hs.1.1
  have hS₀K : IsSplitTorus ((CommGroupScheme.baseChange bF).obj S₀).toGrp :=
    IsSplitTorus.baseChange bF hS₀
  let rK : D.X →+ characterLattice ((CommGroupScheme.baseChange bF).obj S₀) :=
    (Preadditive.leftComp _ sK).comp L.weight.toAddEquiv.toAddMonoidHom
  have hrK : ∀ x, rK x = sK ≫ L.weight x := fun _ => rfl
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := ℤ) (M := rationalCharacters M)
  let R₀ : Set D.X := D.datum.root '' S ∪ LeviHeight.restrict P L '' (G : Set _)
  have hR₀ : R₀.Finite := (Set.toFinite _).union (G.finite_toSet.image _)
  have : Finite (rK '' R₀) := (hR₀.image _).to_subtype
  -- a cocharacter of the subtorus orthogonal to the restricted generators is trivial
  have hcore : ∀ ν' : cocharacterLattice ((CommGroupScheme.baseChange bF).obj S₀),
      (∀ α ∈ rK '' R₀, latticePairing _ α ν' = 0) → ν' = 0 := by
    intro ν' hν'
    obtain ⟨ν, rfl⟩ := (hS₀.cocharacterLattice_baseChange_bijective bF S₀).surjective ν'
    have hν0 : ν = 0 := by
      refine cocharacter_eq_zero P ha hfin f hf hinc s hs.1.2 ν ?_ ?_
      · apply isCentral_of_pairing_root P s ν
        intro j
        rw [← L.root j]
        exact hν' (rK (D.datum.root (L.index j))) ⟨_, Or.inl ⟨_, (L.index j).2, rfl⟩, rfl⟩
      · have hgen : ∀ χ ∈ (G : Set (rationalCharacters M)), latticePairing S₀
            (s ≫ rationalCharacters.equivCharacterLattice P.torus
              (characterRestrict P.inclusion χ)) ν = 0 := by
          intro χ hχ
          rw [← latticePairing_baseChange bF, characterLattice.baseChange_precomp]
          have h := hν' (rK (LeviHeight.restrict P L χ)) ⟨_, Or.inr ⟨χ, hχ, rfl⟩, rfl⟩
          rw [hrK, weight_restrict] at h
          exact h
        let ℓ : rationalCharacters M →ₗ[ℤ] ℤ :=
          (((latticePairing S₀).flip ν).toAddMonoidHom.comp ((Preadditive.leftComp _ s).comp
            ((rationalCharacters.equivCharacterLattice P.torus).toAddMonoidHom.comp
              (characterRestrict P.inclusion)))).toIntLinearMap
        have hℓ : ℓ = 0 := LinearMap.ext_on hG (fun χ hχ => hgen χ hχ)
        intro χ
        exact LinearMap.congr_fun hℓ χ
    rw [hν0, map_zero]
  -- every weight lies in the span of the generators up to the kernel of restriction
  let rQ : D.XQ →ₗ[ℚ] ℚ ⊗[ℤ] characterLattice ((CommGroupScheme.baseChange bF).obj S₀) :=
    TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ rK.toIntLinearMap
  have hrQ : ∀ x, rQ (toRat x) = toRat (rK x) := fun x => by
    simp only [rQ, toRat_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul]
    rfl
  have hspan : ∀ x : D.X, toRat x ∈ ratSpan R₀ ⊔ LinearMap.ker rQ := by
    intro x
    have hmem : toRat (rK x) ∈ ratSpan (rK '' R₀) := by
      apply (hS₀K.toRat_mem_ratSpan_iff_annihilator (rK '' R₀) (rK x)).mpr
      intro ν' hν'
      rw [hcore ν' hν', map_zero]
    have hmap : ratSpan (rK '' R₀) = (ratSpan R₀).map rQ := by
      simp only [ratSpan, Submodule.map_span, Set.image_image, hrQ]
    rw [hmap] at hmem
    obtain ⟨w, hw, hwx⟩ := hmem
    have hx : toRat x = w + (toRat x - w) := by abel
    rw [hx]
    refine Submodule.add_mem_sup hw ?_
    rw [LinearMap.mem_ker, map_sub, hwx, hrQ, sub_self]
  refine (injective_iff_map_eq_zero (LeviHeight.eval P L ρ e)).mpr ?_
  intro v hv
  have hφr : ∀ χ, e v.val (ratMap D.X (LeviHeight.restrict P L χ)) = 0 :=
    fun χ => DFunLike.congr_fun hv χ
  have hker : LinearMap.ker rQ ≤ LinearMap.ker (e v.val) := by
    have hkerEq : LinearMap.ker rQ = LinearMap.range
        (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ
          (LinearMap.ker rK.toIntLinearMap).subtype) :=
      Module.Flat.ker_lTensor_eq ℚ ℚ rK.toIntLinearMap
    rw [hkerEq]
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    have h0 : (e v.val).comp (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ
        (LinearMap.ker rK.toIntLinearMap).subtype) = 0 := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro q z
      simp only [LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul,
        Submodule.coe_subtype, LinearMap.zero_apply]
      have hq : q ⊗ₜ[ℤ] (z : D.X) = q • ((1 : ℚ) ⊗ₜ[ℤ] (z : D.X)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hq, map_smul]
      have h := eq_zero_of_restrict_eq_zero P L proj hproj ρ e hGal s hs v.2 z z.2
      simp only [ratMap, TensorProduct.mk_apply] at h
      rw [h, smul_zero]
    exact LinearMap.congr_fun h0 y
  have hR₀φ : ratSpan R₀ ≤ LinearMap.ker (e v.val) := by
    rw [ratSpan, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hy with ⟨i, hi, rfl⟩ | ⟨χ, -, rfl⟩
    · exact v.2.1 _ ⟨i, hi, rfl⟩
    · exact hφr χ
  have hφ : e v.val = 0 := by
    apply eq_zero_of_ratMap
    intro x
    exact sup_le hR₀φ hker (hspan x)
  apply Subtype.ext
  have h := congrArg e.symm hφ
  rwa [e.symm_apply_apply, LinearEquiv.map_zero] at h

end Setup

end LeviHeightProof

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Rational characters recover exactly the real cocharacters central in the Levi and fixed
by the given unramified action. -/
theorem leviHeightStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut) (S : Set D.I)
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F (SeparableClosure F) M)
    [IsAffineHom P.torus.toGrp.X.hom] (L : LeviCoordinates P.toSplitPinning D S)
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D) :
    LeviHeightStatement π ρ S M P L e := by
  intro hM hGal
  have : Smooth M.X.hom := hM.smooth
  have : ConnectedSpace M.X.left := hM.connectedSpace
  have : Module.Finite ℤ (rationalCharacters M) := (rationalCharacterLattice F M hM).2
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F M hM).1
  have hres := characterRestriction F M hM A a ha
  have hT : IsTorus P.torus.toGrp := LeviHeightProof.isTorus_torus P
  have : IsAffine P.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : Flat (algebraBaseMap F (SeparableClosure F)) :=
    (fieldExtension_fpqc F (SeparableClosure F)).2.1
  have : Surjective (algebraBaseMap F (SeparableClosure F)) :=
    (fieldExtension_fpqc F (SeparableClosure F)).1
  have hinc : IsClosedSubgroup P.inclusion :=
    IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap F (SeparableClosure F))
      P.isMaximalTorus.2.1
  have hmax : IsMaximalTorus P.inclusion := IsMaximalTorus.of_baseChange hinc P.isMaximalTorus
  have : LocallyOfFiniteType P.torus.toGrp.X.hom := by
    have : IsClosedImmersion P.inclusion.hom.hom.left := hinc
    rw [← Over.w P.inclusion.hom.hom]
    infer_instance
  obtain ⟨g, hg⟩ := ha.1.2.exists_factor_of_isMaximalTorus ha.1.1.1.isTorus hmax
  obtain ⟨S₀, i, hi⟩ := exists_largestSplitSubtorus P.torus
  exact ⟨LeviHeightProof.eval_injective P L π.proj π.surj ρ e hGal ha hres.2
      (Additive.ofMul g) hg hinc (Additive.ofMul i) hi,
    LeviHeightProof.eval_surjective P L π.proj π.surj ρ e hGal a ha.1.1.1 ha.1.2 hres.1
      (Additive.ofMul g) hg⟩

end Langlands.Endoscopy.Weighted
