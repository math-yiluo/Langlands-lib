import Langlands.Ngo.Local.FreeWeilConnected
import Langlands.Ngo.Local.WeilFibreComponentsProof
import Langlands.GroupScheme.RationalFamiliesProof
import Langlands.GroupScheme.Torus.SolvableFixedAlgClosedCore
import Langlands.GroupScheme.Rational.UnipotentRadicalProperties

/-! # Connectedness of the generic equivariant torus -/

noncomputable section
universe u v

open CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
open Langlands.GroupScheme Representation

namespace Langlands.Ngo.Local

open GroupScheme.IdentityComponent

private theorem free_connected {K C X : Type u} [Field K] [IsAlgClosed K]
    [CommRing C] [Algebra K C] [Module.Finite K C]
    [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X] {W : Type v} [Group W] [Finite W]
    (ρ : W →* (C →ₐ[K] C)) (τ : W →* (X ≃ₗ[ℤ] X)) (p : C →ₐ[K] K)
    (hn : (Nat.card W : K) ≠ 0) (hd : Module.finrank K C = Nat.card W)
    (hi : Function.Injective (fun w => p.comp (ρ w)))
    (G : GroupScheme (Spec (CommRingCat.of K))) [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (e : G.affinePointFunctor ≅ FixedWeil.pointFunctor ρ τ) : ConnectedSpace G.X.left := by
  have ht : ∀ q : C →ₐ[K] K, ∃ w, ∀ z, q z = p (ρ w z) := by
    have hb := (Nat.bijective_iff_injective_and_card (fun w => p.comp (ρ w))).mpr
      ⟨hi, le_antisymm (Nat.card_le_card_of_injective _ hi) ((card_algHom_le_finrank K C K).trans_eq hd)⟩
    intro q
    obtain ⟨w, rfl⟩ := hb.surjective q
    exact ⟨w, fun _ => rfl⟩
  let π : Unit →* W := 1
  let α : Representation ℤ Unit X := Representation.trivial ℤ Unit X
  have hα : ∀ i x, α i x = τ (π i) x := by simp [π, α]
  have hp : ∀ w, (∀ z, p (ρ w z) = p z) ↔ w ∈ π.range := by
    intro w
    constructor
    · intro h
      refine ⟨(), hi ?_⟩
      ext z
      simpa [π] using (h z).symm
    · rintro ⟨i, rfl⟩ z
      simp [π]
  have hz : Coinvariants.ker α ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, x⟩, rfl⟩
    simp [α]
  apply connectedSpace_of_forall_mem_range
  intro x
  change x ∈ rationalIdentitySubgroup G
  rw [← ker_rationalComponentProjection, MonoidHom.mem_ker]
  apply (rationalFamilies G _ e x).mpr
  apply (weilFibreComponents ρ τ p hn ht π α hα hp _).mp
  apply ((fixedTorusComponents (K := K)).2 α _).mpr
  rintro y ⟨n, hn', hy⟩
  have hy' : n • y = 0 := hz hy
  have hy'' : (n : ℤ) • y = 0 := by simpa using hy'
  rw [(smul_eq_zero.mp hy'').resolve_left (Int.natCast_ne_zero.mpr hn'.ne')]
  exact map_one _

theorem freeWeilConnected : FreeWeilConnectedStatement.{u,v} := by
  intro F C X _ _ _ _ _ _ _ W _ _ ρ τ L _ _ _ p hn hd hi G _ _ e
  let K := AlgebraicClosure F
  let l : L →ₐ[F] K := IsAlgClosed.lift
  let q : K ⊗[F] C →ₐ[K] K := Algebra.TensorProduct.lift (AlgHom.id K K) (l.comp p)
    fun _ _ => Commute.all _ _
  let σ := FixedWeil.baseAction K ρ
  have hi' : Function.Injective (fun w => q.comp (σ w)) := by
    intro w w' h
    apply hi
    ext z
    apply l.injective
    have he : (1 : K) * l (p (ρ w z)) = 1 * l (p (ρ w' z)) :=
      DFunLike.congr_fun h (1 ⊗ₜ[F] z)
    rw [one_mul, one_mul] at he
    exact he
  have hn' : (Nat.card W : K) ≠ 0 := by
    intro h
    apply hn
    apply (algebraMap F K).injective
    rw [map_natCast, map_zero, h]
  have he : IsIso (FixedWeil.baseComparison K ρ τ e.hom) := by
    unfold FixedWeil.baseComparison
    infer_instance
  apply connectedSpace_of_baseChange (Spec.algebraMap F K) G
  exact free_connected σ τ q hn' (by rw [Module.finrank_baseChange, hd]) hi' _
    (asIso (FixedWeil.baseComparison K ρ τ e.hom))

end Langlands.Ngo.Local
