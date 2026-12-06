import Langlands.Geometry.Building.Admissible.ScalarExtension
import Langlands.Geometry.Building.IntegerValuationBuildingComparison
import Langlands.Geometry.Building.KPApartmentGaloisTransport
import Langlands.Geometry.Building.SplitGaloisScalarExtensionRigidity
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters

/-! # Based comparison of Galois scalar extensions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

open DatumTransport

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {S S' T T' : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "b" => algebraBaseMap k E
local notation "BT" => CommGroupScheme.baseChange b
local notation "BG" => GroupScheme.baseChange b

/-- Transport along a base-changed isomorphism carries the semilinear action
to the action for the new group and torus. -/
theorem RootFunctionFamily.transportEquiv_galoisAction_baseChange
    (e : T ≅ T') (f : G ≅ H) (σ : E ≃ₐ[k] E)
    (φ : RootFunctionFamily ((BT).obj T) (baseChanged k E G)) :
    transportEquiv ((BT).mapIso e) ((BG).mapIso f) (galoisAction k E T G σ φ) =
      galoisAction k E T' H σ (transportEquiv ((BT).mapIso e) ((BG).mapIso f) φ) := by
  apply RootFunctionFamily.ext
  intro χ g
  simp only [transportEquiv_apply, galoisAction_apply, characterLattice.congr_symm_apply,
    Functor.mapIso_inv, Functor.mapIso_hom]
  rw [characterLattice.galoisRepresentation_precompose k E e.hom σ⁻¹ χ,
    rationalConjugate_map k E f.inv σ⁻¹ g]

/-- The direction of scalar extension is natural in the two torus inclusions. -/
theorem scalarExtensionDirection_basedComparison (e : S ≅ S') (q : T ≅ T')
    (s : S ⟶ T) (s' : S' ⟶ T') (hs : s ≫ q.hom = e.hom ≫ s') (z : V S) :
    cocharacterRealCongr ((BT).mapIso q) (scalarExtensionDirection E s z) =
      scalarExtensionDirection E s' (cocharacterRealCongr e z) := by
  have hl :
      (cocharacterRealCongr ((BT).mapIso q)).toLinearMap.comp (scalarExtensionDirection E s) =
        (scalarExtensionDirection E s').comp (cocharacterRealCongr e).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r ν
    change cocharacterRealCongr ((BT).mapIso q) (scalarExtensionDirection E s (r ⊗ₜ[ℤ] ν)) =
      scalarExtensionDirection E s' (cocharacterRealCongr e (r ⊗ₜ[ℤ] ν))
    rw [cocharacterRealCongr_tmul]
    simp only [scalarExtensionDirection, LinearMap.comp_apply, cocharacterMapReal_tmul,
      LinearMap.baseChange_tmul]
    rw [cocharacterRealCongr_tmul, Functor.mapIso_hom]
    change (r ⊗ₜ[ℤ] (cocharacterLattice.baseChange b T (ν ≫ s) ≫ (BT).map q.hom)) =
      (r ⊗ₜ[ℤ] cocharacterLattice.baseChange b T' ((ν ≫ e.hom) ≫ s'))
    rw [← cocharacterLattice.baseChange_comp, Category.assoc, hs, Category.assoc]
  exact DFunLike.congr_fun hl z

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  {w : Valuation E (WithZero (Multiplicative ℤ))}
  {j : T.toGrp ⟶ G} {j' : T'.toGrp ⟶ H}

private instance affineBaseChange (J : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom J.X.hom] : IsAffineHom (baseChanged k E J).X.hom := by
  change IsAffineHom (Limits.pullback.snd J.X.hom b)
  infer_instance

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
/-- The base-changed inclusions form the transported based square. -/
theorem scalarExtension_baseChange_square (q : T ≅ T') (f : G ≅ H)
    (h : j ≫ f.hom = CommGroupScheme.groupHom q.hom ≫ j') :
    (BG).map j ≫ ((BG).mapIso f).hom = CommGroupScheme.groupHom ((BT).mapIso q).hom ≫ (BG).map j' := by
  change (BG).map j ≫ (BG).map f.hom = (BG).map (CommGroupScheme.groupHom q.hom) ≫ (BG).map j'
  rw [← Functor.map_comp, ← Functor.map_comp, h]

private theorem compare_vadd {F : Type u} [Field F]
    {U U' : CommGroupScheme (Spec (CommRingCat.of F))}
    {J J' : GroupScheme (Spec (CommRingCat.of F))}
    {i : U.toGrp ⟶ J} {i' : U'.toGrp ⟶ J'}
    [Mono i.hom.hom.left] [Mono i'.hom.hom.left]
    [IsAffineHom J.X.hom] [IsAffineHom J'.X.hom]
    {ω : Fˣ → ℝ} (A : KPApartmentData i ω) (A' : KPApartmentData i' ω)
    (q : U ≅ U') (f : J ≅ J')
    (h : i ≫ f.hom = CommGroupScheme.groupHom q.hom ≫ i')
    (x₀ : A.Apartment) (h₀ : RootFunctionFamily.transportEquiv q f x₀.val ∈ A'.carrier)
    (z : V U) (x : A.Apartment) :
    A.apartmentTransportAffineEquivOfMem q f h A' x₀ h₀
      ((rootAnnihilator i).mkQ z +ᵥ x) =
      (rootAnnihilator i').mkQ (cocharacterRealCongr q z) +ᵥ
        A.apartmentTransportAffineEquivOfMem q f h A' x₀ h₀ x := by
  rw [AffineEquiv.map_vadd, KPApartmentData.apartmentTransportAffineEquivOfMem_linear]
  rfl

set_option maxHeartbeats 650000 in
/-- Transport a Galois scalar extension through based isomorphisms on the ground
group and centralizer torus. The upper comparison can use any compatible
presentation of the transported apartment. -/
theorem IsGaloisScalarExtension.basedComparison
    (B : IntegerValuationBuildingData v G) (B' : IntegerValuationBuildingData v H)
    (e : B.S ≅ B'.S) (f : G ≅ H)
    (h : B.i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ B'.i)
    (q : T ≅ T') (hj : j ≫ f.hom = CommGroupScheme.groupHom q.hom ≫ j')
    (s : B.S ⟶ T) (s' : B'.S ⟶ T') (hs : s ≫ q.hom = e.hom ≫ s')
    (hs' : CommGroupScheme.groupHom s' ≫ j' = B'.i)
    [hm : Mono ((BG).map j).hom.hom.left] [hm' : Mono ((BG).map j').hom.hom.left]
    (D : @KPApartmentData E _ ((BT).obj T) (baseChanged k E G) ((BG).map j) hm
      (affineBaseChange G) (IntegerValuation.order w))
    (D' : @KPApartmentData E _ ((BT).obj T') (baseChanged k E H) ((BG).map j') hm'
      (affineBaseChange H) (IntegerValuation.order w))
    (x₀ : D.Apartment)
    (h₀ : RootFunctionFamily.transportEquiv ((BT).mapIso q) ((BG).mapIso f) x₀.val ∈ D'.carrier)
    {n : ℕ} {θ : B.ReducedBuilding → D.ReducedBuilding}
    (hθ : IsGaloisScalarExtension E w j B s D n θ) :
    IsGaloisScalarExtension E w j' B' s' D' n
      (D.reducedBuildingTransportEquivOfMem ((BT).mapIso q) ((BG).mapIso f)
        (scalarExtension_baseChange_square (E := E) q f hj) D' x₀ h₀ ∘ θ ∘
        (B.buildingComparison B' e f h).symm) := by
  let hE := scalarExtension_baseChange_square (E := E) q f hj
  let p := B.buildingComparison B' e f h
  let pD := D.reducedBuildingTransportEquivOfMem ((BT).mapIso q) ((BG).mapIso f) hE D' x₀ h₀
  let a := B.apartmentComparison B' e f h
  let aD := D.apartmentTransportAffineEquivOfMem ((BT).mapIso q) ((BG).mapIso f) hE D' x₀ h₀
  refine ⟨hs', ?_, ?_⟩
  · intro g y
    obtain ⟨g₀, hg₀⟩ := (pointsEquiv f).surjective g
    have hg : rationalPoints.map f.hom g₀ = g := hg₀
    let x := p.symm y
    have hy : p x = y := p.apply_symm_apply y
    have hgy : p.symm (g • y) = g₀ • x := by
      apply p.injective
      rw [Equiv.apply_symm_apply]
      exact ((B.buildingComparison_smul B' e f h g₀ x).trans
        (congrArg₂ (· • ·) hg hy)).symm
    change pD (θ (p.symm (g • y))) = rationalExtend k E H g • pD (θ x)
    rw [hgy, hθ.equivariant, D.reducedBuildingTransportEquivOfMem_smul, ← hg,
      rationalExtend_map k E f.hom g₀]
    rfl
  · obtain ⟨α, hα, hαv, hαfixed⟩ := hθ.apartment
    refine ⟨aD ∘ α ∘ a.symm, ?_, ?_, ?_⟩
    · intro y
      let x := a.symm y
      have hxy : p.symm (B'.apartmentMap y) = B.apartmentMap x := by
        apply p.injective
        rw [Equiv.apply_symm_apply]
        exact ((B.buildingComparison_apartmentMap B' e f h x).trans
          (congrArg B'.apartmentMap (a.apply_symm_apply y))).symm
      change pD (θ (p.symm (B'.apartmentMap y))) = D'.apartmentMap (aD (α x))
      rw [hxy, hα]
      exact D.reducedBuildingTransportEquivOfMem_apartmentMap _ _ _ _ _ _ _
    · intro y z
      obtain ⟨z₀, rfl⟩ := (cocharacterRealCongr e).surjective z
      let x := a.symm y
      have ha (u : V B.S) (y₀ : B.Apartment) :
          a ((rootAnnihilator B.i).mkQ u +ᵥ y₀) =
            (rootAnnihilator B'.i).mkQ (cocharacterRealCongr e u) +ᵥ a y₀ := by
        rw [AffineEquiv.map_vadd]
        rfl
      have hx : a.symm ((rootAnnihilator B'.i).mkQ (cocharacterRealCongr e z₀) +ᵥ y) =
          (rootAnnihilator B.i).mkQ z₀ +ᵥ x := by
        apply a.injective
        rw [AffineEquiv.apply_symm_apply, ha, a.apply_symm_apply]
      change aD (α (a.symm ((rootAnnihilator B'.i).mkQ (cocharacterRealCongr e z₀) +ᵥ y))) =
        (rootAnnihilator ((BG).map j')).mkQ
          ((n : ℝ) • scalarExtensionDirection E s' (cocharacterRealCongr e z₀)) +ᵥ aD (α x)
      rw [hx, hαv]
      have hz := @compare_vadd E _ ((BT).obj T) ((BT).obj T') (baseChanged k E G)
        (baseChanged k E H) ((BG).map j) ((BG).map j') hm hm'
        (affineBaseChange G) (affineBaseChange H) (IntegerValuation.order w) D D'
        ((BT).mapIso q) ((BG).mapIso f) hE x₀ h₀ ((n : ℝ) • scalarExtensionDirection E s z₀) (α x)
      refine hz.trans ?_
      rw [map_smul, scalarExtensionDirection_basedComparison e q s s' hs]
    · intro y σ
      change RootFunctionFamily.galoisAction k E T' H σ (aD (α (a.symm y))).val =
        (aD (α (a.symm y))).val
      change RootFunctionFamily.galoisAction k E T' H σ
        (RootFunctionFamily.transportEquiv ((BT).mapIso q) ((BG).mapIso f) (α (a.symm y)).val) = _
      rw [← RootFunctionFamily.transportEquiv_galoisAction_baseChange, hαfixed]
      rfl

set_option maxHeartbeats 650000 in
/-- Two Galois lifts at the same normalization commute with the corresponding
based isomorphisms when the target upper torus is split maximal. -/
theorem IsGaloisScalarExtension.eq_basedComparison
    [LocallyOfFiniteType H.X.hom] [IsAffineHom T'.toGrp.X.hom] [LocallyOfFiniteType T'.toGrp.X.hom]
    [IsGalois k E]
    (B : IntegerValuationBuildingData v G) (B' : IntegerValuationBuildingData v H)
    (e : B.S ≅ B'.S) (f : G ≅ H)
    (h : B.i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ B'.i)
    (q : T ≅ T') (hj : j ≫ f.hom = CommGroupScheme.groupHom q.hom ≫ j')
    (s : B.S ⟶ T) (s' : B'.S ⟶ T') (hs : s ≫ q.hom = e.hom ≫ s')
    [hm : Mono ((BG).map j).hom.hom.left] [hm' : Mono ((BG).map j').hom.hom.left]
    [Finite (relativeRoots (T := (BT).obj T') ((BG).map j'))]
    (hs' : IsLargestSplitSubtorus (CommGroupScheme.groupHom s'))
    (hTE : IsSplitTorus ((BT).obj T').toGrp)
    (hHE : IsConnectedReductive (baseChanged k E H))
    (hmax : IsMaximalTorus (T := (BT).obj T') ((BG).map j'))
    (D : @KPApartmentData E _ ((BT).obj T) (baseChanged k E G) ((BG).map j) hm
      (affineBaseChange G) (IntegerValuation.order w))
    (D' : @KPApartmentData E _ ((BT).obj T') (baseChanged k E H) ((BG).map j') hm'
      (affineBaseChange H) (IntegerValuation.order w))
    (x₀ : D.Apartment)
    (h₀ : RootFunctionFamily.transportEquiv ((BT).mapIso q) ((BG).mapIso f) x₀.val ∈ D'.carrier)
    {n : ℕ} (hn : 0 < n)
    {θ : B.ReducedBuilding → D.ReducedBuilding} {θ' : B'.ReducedBuilding → D'.ReducedBuilding}
    (hθ : IsGaloisScalarExtension E w j B s D n θ)
    (hθ' : IsGaloisScalarExtension E w j' B' s' D' n θ')
    (x : B.ReducedBuilding) :
    D.reducedBuildingTransportEquivOfMem ((BT).mapIso q) ((BG).mapIso f)
        (scalarExtension_baseChange_square (E := E) q f hj) D' x₀ h₀ (θ x) =
      θ' (B.buildingComparison B' e f h x) := by
  let Q := D.reducedBuildingTransportEquivOfMem ((BT).mapIso q) ((BG).mapIso f)
    (scalarExtension_baseChange_square (E := E) q f hj) D' x₀ h₀
  let C := B.buildingComparison B' e f h
  have hlo := @IsGaloisScalarExtension.basedComparison k E _ _ _ G H T T' _ _ v w j j'
    B B' e f h q hj s s' hs hθ'.comp_eq hm hm' D D' x₀ h₀ n θ hθ
  have heq := @IntegerValuationBuildingData.eq_of_isGaloisScalarExtension
    k E _ _ _ _ H _ _ T' _ _ v B' j' s' hm' _ hs' hTE w D' hHE hmax n hn
    (Q ∘ θ ∘ C.symm) θ' hlo hθ'
  exact (congrArg (fun y => Q (θ y)) (C.symm_apply_apply x).symm).trans (congrFun heq (C x))

end Langlands.Geometry.Building
