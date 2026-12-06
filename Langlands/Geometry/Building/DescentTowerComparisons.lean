import Langlands.Geometry.Building.CrossTorusComposition
import Langlands.Geometry.Building.GaloisScalarExtensionBasedComparison
import Langlands.Geometry.Building.SplitTowerRebasedExtension
import Langlands.Geometry.Building.TowerBaseChangeCoherence

/-! # Composition of the based comparisons in a descent tower -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

namespace KPApartmentData

variable {k : Type u} [Field k]
  {T₁ T₂ T₃ : CommGroupScheme (Spec (CommRingCat.of k))}
  {G₁ G₂ G₃ : GroupScheme (Spec (CommRingCat.of k))}
  {i₁ : T₁.toGrp ⟶ G₁} {i₂ : T₂.toGrp ⟶ G₂} {i₃ : T₃.toGrp ⟶ G₃}
  [Mono i₁.hom.hom.left] [Mono i₂.hom.hom.left] [Mono i₃.hom.hom.left]
  [IsAffineHom G₁.X.hom] [IsAffineHom G₂.X.hom] [IsAffineHom G₃.X.hom]
  {ω : kˣ → ℝ}
  {A₁ : KPApartmentData i₁ ω} {A₂ : KPApartmentData i₂ ω} {A₃ : KPApartmentData i₃ ω}

/-- Characterize a comparison map by its rational-point action and its
transport of full valuation families on the apartment. -/
structure FollowsBasedIso (e : T₁ ≅ T₂) (f : G₁ ≅ G₂)
    (M : A₁.ReducedBuilding → A₂.ReducedBuilding) : Prop where
  smul (g : rationalPoints G₁) (x : A₁.ReducedBuilding) :
    M (g • x) = rationalPoints.map f.hom g • M x
  chart (x : A₁.Apartment) : ∃ y : A₂.Apartment,
    M (A₁.apartmentMap x) = A₂.apartmentMap y ∧
      y.val = RootFunctionFamily.transportEquiv e f x.val

/-- The chart and point actions determine the comparison map. -/
theorem FollowsBasedIso.unique {e : T₁ ≅ T₂} {f : G₁ ≅ G₂}
    {M N : A₁.ReducedBuilding → A₂.ReducedBuilding}
    (hM : FollowsBasedIso e f M) (hN : FollowsBasedIso e f N) : M = N := by
  funext y
  obtain ⟨g, x, rfl⟩ := A₁.exists_smul_apartmentMap y
  obtain ⟨z, hz, hzval⟩ := hM.chart x
  obtain ⟨w, hw, hwval⟩ := hN.chart x
  have he : z = w := Apartment.ext (hzval.trans hwval.symm)
  rw [hM.smul, hN.smul, hz, hw, he]

/-- The characterization composes with the isomorphisms of actual groups and tori. -/
theorem FollowsBasedIso.comp {e : T₁ ≅ T₂} {f : G₁ ≅ G₂}
    {e' : T₂ ≅ T₃} {f' : G₂ ≅ G₃}
    {M : A₁.ReducedBuilding → A₂.ReducedBuilding}
    {N : A₂.ReducedBuilding → A₃.ReducedBuilding}
    (hM : FollowsBasedIso e f M) (hN : FollowsBasedIso e' f' N) :
    FollowsBasedIso (e ≪≫ e') (f ≪≫ f') (N ∘ M) := by
  constructor
  · intro g x
    change N (M (g • x)) = rationalPoints.map (f.hom ≫ f'.hom) g • N (M x)
    rw [hM.smul, hN.smul, rationalPoints.map_comp_apply]
  · intro x
    obtain ⟨y, hy, hv⟩ := hM.chart x
    obtain ⟨z, hz, hv'⟩ := hN.chart y
    exact ⟨z, (congrArg N hy).trans hz, hv'.trans ((congrArg _ hv).trans
      (RootFunctionFamily.transportEquiv_trans e f e' f' x.val))⟩

/-- A comparison to a supplied apartment follows its defining isomorphisms. -/
theorem followsBasedIso_ofMem (e : T₁ ≅ T₂) (f : G₁ ≅ G₂)
    (h : i₁ ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ i₂)
    (x₀ : A₁.Apartment) (h₀ : RootFunctionFamily.transportEquiv e f x₀.val ∈ A₂.carrier) :
    FollowsBasedIso e f (A₁.reducedBuildingTransportEquivOfMem e f h A₂ x₀ h₀) :=
  ⟨A₁.reducedBuildingTransportEquivOfMem_smul e f h A₂ x₀ h₀,
    fun x => ⟨A₁.apartmentTransportAffineEquivOfMem e f h A₂ x₀ h₀ x,
      A₁.reducedBuildingTransportEquivOfMem_apartmentMap e f h A₂ x₀ h₀ x, rfl⟩⟩

/-- The forward quotient transport satisfies the same characterization. -/
theorem followsBasedIso_transport (e : T₁ ≅ T₂) (f : G₁ ≅ G₂)
    (h : i₁ ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ i₂) :
    FollowsBasedIso e f (A₁.reducedBuildingTransportEquiv e f h) :=
  ⟨A₁.reducedBuildingTransportEquiv_smul e f h,
    fun x => ⟨A₁.apartmentTransportEquiv e f h x,
      A₁.reducedBuildingTransportEquiv_apartmentMap e f h x, rfl⟩⟩

/-- The inverse quotient transport follows the inverse isomorphisms. -/
theorem followsBasedIso_transport_symm (e : T₁ ≅ T₂) (f : G₁ ≅ G₂)
    (h : i₁ ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ i₂) :
    FollowsBasedIso e.symm f.symm (A₁.reducedBuildingTransportEquiv e f h).symm :=
  ⟨A₁.reducedBuildingTransportEquiv_symm_smul e f h,
    fun x => ⟨(A₁.apartmentTransportEquiv e f h).symm x,
      A₁.reducedBuildingTransportEquiv_symm_apartmentMap e f h x,
      RootFunctionFamily.ext fun _ _ => rfl⟩⟩

omit [Mono i₁.hom.hom.left] [IsAffineHom G₁.X.hom] [IsAffineHom G₂.X.hom] in
/-- When a common ambient isomorphism preserves two torus inclusions, it
determines the torus isomorphism. -/
theorem torusIso_eq_of_square (e e' : T₁ ≅ T₂) (f : G₁ ≅ G₂)
    (he : i₁ ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ i₂)
    (he' : i₁ ≫ f.hom = CommGroupScheme.groupHom e'.hom ≫ i₂) : e = e' := by
  apply Iso.ext
  apply congrArg Additive.ofMul
  have hm : Mono i₂.hom.hom := Over.mono_of_mono_left _
  apply (Grp.forget (Over (Spec (CommRingCat.of k)))).map_injective
  apply hm.right_cancellation
  exact congrArg (Grp.forget (Over (Spec (CommRingCat.of k)))).map (he.symm.trans he')

end KPApartmentData

/-- The comparison of a based building with itself through identity
isomorphisms is the identity on the quotient. -/
theorem IntegerValuationBuildingData.buildingComparison_refl
    {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (B : IntegerValuationBuildingData v G) (x : B.ReducedBuilding) :
    B.buildingComparison B (Iso.refl B.S) (Iso.refl G) (torusTransport_identity_square B.i) x = x := by
  obtain ⟨g, y, rfl⟩ := B.exists_smul_apartmentMap x
  rw [B.buildingComparison_smul, B.buildingComparison_apartmentMap]
  have hy : B.apartmentComparison B (Iso.refl B.S) (Iso.refl G)
      (torusTransport_identity_square B.i) y = y :=
    KPApartmentData.Apartment.ext (RootFunctionFamily.transportEquiv_refl y.val)
  rw [hy]
  congr 1

section Tower

variable (k ℓ K L E : Type u) [Field k] [Field ℓ] [Field K] [Field L] [Field E]
  [Algebra k ℓ] [Algebra k K] [Algebra k L] [Algebra k E] [Algebra ℓ L] [Algebra K L]
  [Algebra ℓ E] [Algebra K E] [Algebra L E]
  [IsScalarTower k ℓ L] [IsScalarTower k K L] [IsScalarTower k ℓ E] [IsScalarTower k K E]
  [IsScalarTower k L E] [IsScalarTower K L E] [IsScalarTower ℓ L E]

private theorem compare_paths {C : Type u} [Category C] {A B D P Q : C}
    (u : A ≅ B) (v : B ≅ D) (s : A ≅ P) (t : P ≅ D) (r : Q ≅ B) (p : Q ≅ D)
    (h₁ : u ≪≫ v = s ≪≫ t) (h₂ : r ≪≫ v = p) :
    s.symm ≪≫ (u ≪≫ r.symm) = t ≪≫ p.symm := by
  rw [← h₂, Iso.trans_symm]
  calc
    s.symm ≪≫ (u ≪≫ r.symm) =
        s.symm ≪≫ ((u ≪≫ v) ≪≫ (v.symm ≪≫ r.symm)) := by
          rw [Iso.trans_assoc u, Iso.self_symm_id_assoc]
    _ = t ≪≫ (v.symm ≪≫ r.symm) := by
      rw [h₁, Iso.trans_assoc s, Iso.symm_self_id_assoc]

/-- Base change of the upper comparison from `L` to `E` agrees with the path
through the direct base change from `k` to `E`. -/
theorem towerBaseChangeIso_descentSquare (G : GroupScheme (Spec (CommRingCat.of k))) :
    (towerBaseChangeIso K L E (baseChanged k K G)).symm ≪≫
        (GroupScheme.baseChange (algebraBaseMap L E)).mapIso
          (towerBaseChangeIso k K L G ≪≫ (towerBaseChangeIso k ℓ L G).symm) =
      towerBaseChangeIso k K E G ≪≫
        (towerBaseChangeIso ℓ L E (baseChanged k ℓ G) ≪≫ towerBaseChangeIso k ℓ E G).symm := by
  rw [Functor.mapIso_trans, Functor.mapIso_symm]
  exact compare_paths _ (towerBaseChangeIso k L E G) _ _ _ _
    (towerBaseChangeIso_coherence k K L E G) (towerBaseChangeIso_coherence k ℓ L E G)

end Tower

end Langlands.Geometry.Building
