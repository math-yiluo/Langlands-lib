import Langlands.Stabilization.Local.WeightedPadic.ApartmentAlignment
import Langlands.GroupScheme.Rational.PositiveRootStabilizerAveraging
import Langlands.GroupScheme.Rational.RootSupportFiniteness

/-! # Matching the based actions on a maximal split torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.FixedSubtorusReflection

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace BasedApartmentAction
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {θ : G ≅ G}

/-- Two rational corrections that send a given chamber to the same chamber
induce the same torus automorphism. -/
private theorem unique (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (a b : T ≅ T) (g h : Over.mk (𝟙 _) ⟶ G.X)
    (ha : i ≫ θ.hom ≫ (G.innerIso g).hom = CommGroupScheme.groupHom a.hom ≫ i)
    (hb : i ≫ θ.hom ≫ (G.innerIso h).hom = CommGroupScheme.groupHom b.hom ≫ i)
    (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν)
    (hs : ∀ α ∈ relativeRoots i, 0 < latticePairing T α (ν ≫ a.hom) ↔
      0 < latticePairing T α (ν ≫ b.hom)) : a = b := by
  have := hi.isSplitSubtorus.mono
  have hn : IsNormalizingPoint i (h * g⁻¹) (a.symm ≪≫ b) := by
    unfold IsNormalizingPoint
    rw [innerIso_mul_hom, innerIso_inv_hom]
    have hia : CommGroupScheme.groupHom a.inv ≫ i ≫ θ.hom ≫ (G.innerIso g).hom = i := by
      rw [ha, ← Category.assoc]
      change CommGroupScheme.groupHom (a.inv ≫ a.hom) ≫ i = i
      rw [Iso.inv_hom_id]
      exact Category.id_comp i
    change _ = CommGroupScheme.groupHom a.inv ≫ CommGroupScheme.groupHom b.hom ≫ i
    rw [← hb]
    conv_lhs => lhs; rw [← hia]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  let n : normalizerPoints i := ⟨h * g⁻¹, _, hn⟩
  have hg : IsGenericCocharacter i (ν ≫ b.hom) :=
    (isGenericCocharacter_of_transport_iff b (θ ≪≫ G.innerIso h) hb ν).mpr hν
  have ht : (QuotientGroup.mk n : relativeWeylGroup i) = 1 := by
    apply hasTrivialPositiveRootStabilizer i hG hi hg
    intro α hα
    rw [relativeWeylCharacterAction_mk, weylAction_eq i (n := n) hn, latticePairing_comp,
      Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]
    exact hs α hα
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at ht
  have he : a.symm ≪≫ b = Iso.refl T := hn.unique i ht
  simpa using (congrArg (fun e => a ≪≫ e) he).symm

end BasedApartmentAction

theorem apartmentAlignment : ApartmentAlignmentStatement.{u} := by
  intro F _ G _ θ hG T i hi
  have := hi.isSplitSubtorus.mono
  constructor
  · obtain ⟨g, σ, hσ, ν, hν, hgen⟩ := exists_twist_fixed_generic hG hi θ
    exact ⟨⟨g, σ, hσ, ν, hν, hgen⟩⟩
  intro A B
  have : Smooth G.X.hom := hG.smooth
  let : Fintype (relativeRoots i) := (hi.isSplitSubtorus.1.finite_relativeRoots i).fintype
  obtain ⟨D, _⟩ := relativeRootReflectionExistence F G hG T i hi
  obtain ⟨n, τ, hn, hs⟩ := exists_normalizing_sign_eq D hi.isSplitSubtorus.1
    B.ν A.ν B.generic A.generic
  refine ⟨n, τ, hn, BasedApartmentAction.unique (θ := θ) hG hi _ _ (n * A.g)
    (B.g * (n ≫ θ.hom.hom.hom)) ?_ ?_ A.ν A.generic ?_⟩
  · rw [innerIso_mul_hom, ← Category.assoc θ.hom, ← Category.assoc, A.compat,
      Category.assoc, show i ≫ (G.innerIso n).hom = _ from hn]
    rfl
  · rw [innerIso_mul_hom, ← Category.assoc θ.hom, ← innerIso_hom_comp,
      ← Category.assoc, ← Category.assoc, show i ≫ (G.innerIso n).hom = _ from hn,
      Category.assoc, Category.assoc, B.compat]
    rfl
  · intro α hα
    have hα' := hom_comp_mem_relativeRoots (θ ≪≫ G.innerIso B.g) B.σ B.compat hα
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, A.fixed, ← Category.assoc,
      ← latticePairing_comp B.σ.hom, ← hs _ hα, ← hs _ hα', latticePairing_comp, B.fixed]

#check apartmentAlignment

end Langlands.Stabilization.Local.WeightedPadic
