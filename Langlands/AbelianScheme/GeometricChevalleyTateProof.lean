import Langlands.AbelianScheme.GeometricChevalleyTate
import Langlands.AbelianScheme.CommutativeChevalleyTateRankProof
import Langlands.AbelianScheme.ChevalleyQuotientTateSurjectiveProof
import Langlands.GroupScheme.SmoothFieldComponent

/-! # Exactness and dimensions of the geometric Chevalley Tate sequence -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.Tate.PrimeAdic

/-- The inclusion of a kernel is injective on compatible torsion systems. -/
theorem map_kernelι_injective {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsCommMonObj G.X] [IsCommMonObj H.X] (T : Over S) (ℓ : ℕ) [Fact ℓ.Prime]
    (f : G ⟶ H) : Function.Injective (map T ℓ (kernelι f)) := by
  intro x y h
  apply Subtype.ext
  funext n
  apply toSection_injective _ _ (ℓ ^ n)
  apply (cancel_mono (kernelι f).hom.hom).mp
  exact congrArg (fun z : Integral G T ℓ => (Additive.toMul (z.val n)).val) h

end Langlands.GroupScheme.Tate.PrimeAdic

namespace Langlands.AbelianScheme

open CommGroupScheme

private theorem baseChange_shortExact {R : Type} [CommRing R]
    (K : Type) [Field K] [Algebra R K] [Module.Flat R K]
    {L M N : Type*} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : L →ₗ[R] M} {g : M →ₗ[R] N}
    (hi : Function.Injective f) (he : Function.Exact f g) (hs : Function.Surjective g) :
    Function.Injective (f.baseChange K) ∧ Function.Exact (f.baseChange K) (g.baseChange K) ∧
      Function.Surjective (g.baseChange K) :=
  ⟨Module.Flat.lTensor_preserves_injective_linearMap f hi,
    Module.Flat.lTensor_exact K he, LinearMap.baseChange_surjective K hs⟩

open Langlands.GroupScheme.Tate.PrimeAdic in
private theorem tateSpace_shortExact {k : Type u} [Field k] [IsAlgClosed k]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    {G : CommGroupScheme (Spec (CommRingCat.of k))}
    {A : AbelianScheme (Spec (CommRingCat.of k))} (q : G ⟶ A.toCommGroupScheme)
    (hq : IsGeometricChevalleyQuotient G A q) :
    Function.Injective (tateSpaceMap ℓ (CommGroupScheme.kernelι q)) ∧
      Function.Exact (tateSpaceMap ℓ (CommGroupScheme.kernelι q)) (tateSpaceMap ℓ q) ∧
      Function.Surjective (tateSpaceMap ℓ q) := by
  have hi := map_kernelι_injective (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q)
  have he := map_kernelι_exact ℓ (Over.mk (𝟙 _)) (CommGroupScheme.groupHom q)
  obtain ⟨hsm, hsurj, hker, haff, hconn⟩ := hq
  have hs := chevalleyQuotientTateSurjective k ℓ hℓ G A q hsm hsurj hker haff hconn
  have := padic_flat ℓ
  obtain ⟨hi', he', hs'⟩ := baseChange_shortExact ℚ_[ℓ] hi he hs
  exact baseChange_shortExact (PadicAlgCl ℓ) hi' he' hs'

/-- The geometric Chevalley sequence on Tate spaces is linearly split, with the
rank bound on the middle term and the exact rank of the abelian quotient. -/
theorem geometricChevalleyTate : GeometricChevalleyTateStatement.{u} := by
  intro k _ _ ℓ _ hℓ G d hd hconn A a ha q hq
  obtain ⟨hi, he, hs⟩ := tateSpace_shortExact ℓ hℓ q hq
  have hsplit := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hs)
  have : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d _
  obtain ⟨hsm, hsurj, hker, haff, hkerConn⟩ := hq
  obtain ⟨hGfin, hGrank, -⟩ := commutativeChevalleyTateRank k ℓ hℓ G d hd
    (GroupScheme.quasiCompact_of_smooth_connected G.toGrp) hconn A a ha q
    hsm hsurj hker haff hkerConn
  have hunit : IsUnit (ℓ : Γ(Spec (CommRingCat.of k), ⊤)) := by
    let φ := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
    rw [← isUnit_map_iff φ, map_natCast]
    exact hℓ.isUnit
  obtain ⟨-, hAfin, hArank⟩ := Tate.PrimeAdic.geometricPrimeAdicRank _ A a ha ℓ hunit k (𝟙 _)
  have : FiniteDimensional (PadicAlgCl ℓ) (G.TateSpace ℓ) := by
    unfold TateSpace
    infer_instance
  refine ⟨hi, he, hs, hsplit, FiniteDimensional.of_injective _ hi, this, ?_, ?_, ?_⟩
  · unfold TateSpace
    infer_instance
  · unfold TateSpace
    rw [Module.finrank_baseChange]
    exact hGrank
  · unfold TateSpace
    rw [Module.finrank_baseChange]
    exact hArank

end Langlands.AbelianScheme
