import Langlands.Stabilization.Coefficient.EvenGLCoefficient
import Langlands.Stabilization.Coefficient.EvenGLDatumProof
import Langlands.Stabilization.Coefficient.EvenGLCentresProof
import Langlands.Stabilization.Coefficient.KerOneProof
import Langlands.Stabilization.Coefficient.SimpleValuesProof
import Langlands.Stabilization.Coefficient.FixedCoordinatesProof

/-! # The coefficients of the pinned even twist of the general linear group -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter

/-- The doubled sign matrix is not the identity in positive dimension. -/
theorem graph_neg_one_ne_one {n : ℕ} (hn : 0 < n) (θ : ComplexGL n ≃* ComplexGL n) :
    Doubling.graph θ (-1) ≠ 1 := by
  intro h
  rw [← map_one (Doubling.graph θ)] at h
  have h1 := congrArg (fun g : ComplexGL n => (g : Matrix (Fin n) (Fin n) ℂ) ⟨0, hn⟩ ⟨0, hn⟩)
    (Doubling.graph_injective θ h)
  norm_num at h1

/-- A quotient by a normal subgroup equal to the whole group is cyclic. -/
private theorem isCyclic_quotient_of_eq_top {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (h : N = ⊤) : IsCyclic (G ⧸ N) := by
  have : Subsingleton (G ⧸ N) := ⟨fun a b => by
    induction a using QuotientGroup.induction_on
    induction b using QuotientGroup.induction_on
    exact QuotientGroup.eq.mpr (h ▸ Subgroup.mem_top _)⟩
  infer_instance

/-- If the pullback negates a generator of the ambient character module whose image
generates the split lattice, then the descended action is negation. -/
theorem theta_eq_neg {W : Type*} [Group W] [TopologicalSpace W] {F : Type} [Field F]
    [NumberField F] {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {D : EndoscopicDatum L a} (A : GlobalData F D) (e : ℤ ≃ₗ[ℤ] A.G.M)
    (hpull : ∀ m, A.pull (e m) = e (-m)) (u : A.G.splitLattice ≃ₗ[ℤ] ℤ)
    (hu : ∀ m, u (A.G.splitMap (e m)) = m) (x : A.G.splitLattice) : A.θ x = -x := by
  have hx : A.G.splitMap (e (u x)) = x := u.injective (hu (u x))
  rw [← hx, A.descends, hpull, map_neg, map_neg]

/-- The values in one positive even dimension, from the datum, the centre coordinates and
the vanishing of the localization kernels for cyclic action. -/
theorem pinnedGLValues_of (hdatum : EvenGLDatumStatement) (hcentres : EvenGLCentresStatement)
    (hker : KerOneStatement) {n : ℕ} (hn : 0 < n) (he : Even n) : PinnedGLValues n := by
  intro F _ _
  obtain ⟨⟨R, hR⟩, hall⟩ := hdatum F n hn he
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA⟩ := hcentres F n hn he R hR
    exact ⟨R, A, hR, hA⟩
  · intro R hR A hA
    obtain ⟨_, hgeom, _, _, _, hV⟩ := hall R hR
    obtain ⟨_, hGk, hHk, e, _, _, _, hpull, u, hu⟩ := hA
    exact simpleValues_of_neg hker fixedCoordinates A hgeom (graph_neg_one_ne_one hn R.θ) hV
      (isCyclic_quotient_of_eq_top _ hGk) (isCyclic_quotient_of_eq_top _ hHk) u
      (theta_eq_neg A e hpull u hu)

/-- The coefficient statement follows from the datum, the centre coordinates and the
localization kernels. -/
theorem evenGLCoefficient_of (hdatum : EvenGLDatumStatement) (hcentres : EvenGLCentresStatement)
    (hker : KerOneStatement) : EvenGLCoefficientStatement :=
  ⟨fun _ hn he => pinnedGLValues_of hdatum hcentres hker hn he,
    pinnedGLValues_of hdatum hcentres hker (by norm_num) ⟨1, rfl⟩,
    pinnedGLValues_of hdatum hcentres hker (by norm_num) ⟨2, rfl⟩⟩

/-- Global coefficients for the pinned twist of `GL n` in every positive even
dimension, including the specializations to `GL 2` and `GL 4`. -/
theorem evenGLCoefficient : EvenGLCoefficientStatement :=
  evenGLCoefficient_of evenGLDatum evenGLCentres kerOneFacts

end Langlands.Stabilization.Coefficient
