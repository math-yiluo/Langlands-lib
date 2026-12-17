import Langlands.GroupScheme.Rational.FiniteGaloisCocycleValues
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceFiniteProductSections
import Langlands.Ngo.Counting.TorsorRealization

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.PresheafTorsor
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Counting.Realization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open Cocycle

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  [FiniteDimensional k L] [IsGalois k L]

local notation "U" => ringTest k L
local notation "Γ" => Gal(L/k)

private theorem graphsColimit :
    Nonempty (IsColimit (Cofan.mk (U ⊗ U).left (fun σ : Γ => (galoisPair σ).left))) := by
  apply (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).mpr
  let e := Descent.galoisIndexEquiv k L
  let i := Sigma.reindex e (fun _ : Γ => (U).left)
  have h : i.hom ≫ Sigma.desc (fun σ : Γ => (galoisPair σ).left) =
      Sigma.desc (Descent.finiteGaloisComponent k L) := by
    apply Sigma.hom_ext
    intro j
    dsimp [i]
    rw [Sigma.ι_reindex_hom_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    apply pullback.hom_ext
    · refine Eq.trans ?_ (Descent.finiteGaloisComponent_fst k L j).symm
      exact congrArg (fun f => f.left) (galoisPair_fst (e j))
    · refine Eq.trans ?_ (Descent.finiteGaloisComponent_snd k L j).symm
      exact congrArg (fun f => f.left) (galoisPair_snd (e j))
  change IsIso (Sigma.desc (fun σ : Γ => (galoisPair σ).left))
  have hIso : IsIso (i.hom ≫ Sigma.desc (fun σ : Γ => (galoisPair σ).left)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left i.hom _

variable {G : GroupScheme (Spec (CommRingCat.of k))}

/-- Two maps to the finite Galois cover differ locally by an automorphism. -/
private theorem graph_ext {T W : Over (Spec (CommRingCat.of k))} (a b : T ⟶ U)
    {f g : T ⟶ W}
    (h : ∀ {V : Over (Spec (CommRingCat.of k))} (t : V ⟶ T) (σ : Γ),
      t ≫ b = (t ≫ a) ≫ ringTestMap k σ.toAlgHom → t ≫ f = t ≫ g) : f = g := by
  have hc := FppfCoproduct.covering (fun _ : Γ => U) (U ⊗ U) galoisPair
    (graphsColimit (k := k) (L := L)).some
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp ((schemeSheaf _).obj W).property _
    ((fppfTopology _).pullback_stable (lift a b) hc)
  apply_fun ULift.up.{u+1} using ULift.up_injective
  apply hs.isSeparatedFor.ext
  intro V t ht
  obtain ⟨_, r, _, ⟨σ⟩, hr⟩ := ht
  apply congrArg ULift.up
  apply h t σ
  have h₁ := congrArg (fun x => x ≫ fst U U) hr
  have h₂ := congrArg (fun x => x ≫ snd U U) hr
  simp only [Category.assoc, galoisPair_fst, galoisPair_snd, lift_fst, lift_snd,
    Category.comp_id] at h₁ h₂
  rw [← h₁, ← h₂]

/-- Extend Galois values to a natural cocycle on arbitrary pairs of maps. -/
theorem exists_cocycle (z : Γ → (U ⟶ G.X))
    (hz : ∀ σ τ, z (σ * τ) = z σ * (ringTestMap k σ.toAlgHom ≫ z τ)) :
    ∃ ξ : Cocycle G U, ∀ σ : Γ, ξ.toFun (𝟙 _) (ringTestMap k σ.toAlgHom) = z σ := by
  obtain ⟨d, hd⟩ := (FppfCoproduct.sections_bijective ((schemeSheaf _).obj G.X)
    (fun _ : Γ => U) (U ⊗ U) galoisPair (graphsColimit (k := k) (L := L)).some).2
    (fun σ => ULift.up (z σ))
  let c {T : Over (Spec (CommRingCat.of k))} (a b : T ⟶ U) := lift a b ≫ d.down
  have hn {T V : Over (Spec (CommRingCat.of k))} (t : V ⟶ T) (a b : T ⟶ U) :
      c (t ≫ a) (t ≫ b) = t ≫ c a b := by simp only [c, ← Category.assoc, comp_lift]
  have hp (σ : Γ) : c (𝟙 _) (ringTestMap k σ.toAlgHom) = z σ :=
    congrArg ULift.down (congrFun hd σ)
  have hg {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ U) (σ : Γ) :
      c a (a ≫ ringTestMap k σ.toAlgHom) = a ≫ z σ := by
    rw [← hp, ← hn, Category.comp_id]
  refine ⟨⟨@c, @hn, ?_⟩, hp⟩
  intro T a b e
  apply graph_ext a b
  intro V t σ hσ
  rw [MonObj.comp_mul, ← hn, ← hn, ← hn, hσ, hg]
  apply graph_ext (t ≫ a ≫ ringTestMap k σ.toAlgHom) (t ≫ e)
  intro W s τ hτ
  rw [MonObj.comp_mul, ← hn, ← hn, hτ, Category.assoc t a (ringTestMap k σ.toAlgHom), hg]
  simp only [← Category.assoc]
  rw [Category.assoc _ (ringTestMap k σ.toAlgHom), ← ringTestMap_comp]
  change c ((s ≫ t) ≫ a) (((s ≫ t) ≫ a) ≫ ringTestMap k (σ * τ).toAlgHom) = _
  rw [hg, hz, MonObj.comp_mul]
  simp only [Category.assoc]

end Langlands.Ngo.Counting.Realization
