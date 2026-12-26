import Langlands.Endoscopy.Rigid.Global.LocalVanishingDuality
import Langlands.Endoscopy.Rigid.Global.FiniteFactorization

/-! # Local vanishing for the global rigid band

Kaletha, *Global rigid inner forms*, Proposition 3.4.5. A continuous crossed
homomorphism `c` of `Γ_v` into the global rigid band `P` is principal. At every finite
level `i` the image of `c` is a coboundary (`exists_proj_eq_inv_mul_smul`); the sets of
points of `P` whose image at level `i` trivializes the image of `c` there are closed,
nonempty (`proj_surjective`) and decrease along the directed set of indices, so by
compactness of `P` they have a common point, which trivializes `c` itself.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois LevelPoints

universe u

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}

/-- **Local vanishing** (Kaletha, Proposition 3.4.5): at every place, every continuous
crossed homomorphism of the local Galois group into the global rigid band, acting through
the decomposition map, is principal. -/
theorem localBandH1Vanishes (v : Place F) : LocalBandH1Vanishes ι v := by
  intro c hc hcoc
  let X (i : Index F) : Set (P ι (AlgebraicClosure F)) :=
    {p | ∀ σ, proj ι i _ (c σ) = (proj ι i _ p)⁻¹ * decomp ι v σ • proj ι i _ p}
  have closed (i : Index F) : IsClosed (X i) :=
    (isClosed_discrete {q : LevelPoints ι i (AlgebraicClosure F) |
      ∀ σ, proj ι i _ (c σ) = q⁻¹ * decomp ι v σ • q}).preimage (proj ι i _).continuous
  have mono {i j : Index F} (h : i ≤ j) : X j ⊆ X i := by
    intro p hp σ
    rw [← proj_transition h (c σ), hp σ, map_mul, map_inv, transition_smul, proj_transition h]
  have directed : Directed (· ⊇ ·) X := fun i j => by
    obtain ⟨k, hi, hj⟩ := Index.common i j
    exact ⟨k, mono hi, mono hj⟩
  have nonempty (i : Index F) : (X i).Nonempty := by
    obtain ⟨q, hq⟩ := exists_proj_eq_inv_mul_smul v c hc hcoc i
    obtain ⟨p, rfl⟩ := proj_surjective (ι := ι) (i := i) q
    exact ⟨p, hq⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    X directed nonempty (fun i => (closed i).isCompact) closed
  have hp' := Set.mem_iInter.mp hp
  exact ⟨p, fun σ => Subtype.ext (funext fun i => hp' i σ)⟩

/-- Kaletha, Proposition 3.4.5, in the form of `LocalVanishingStatement`; the admissible
tower is not needed. -/
theorem localVanishingStatement : LocalVanishingStatement.{u} :=
  fun _ _ _ _ _ _ v => localBandH1Vanishes v

end Langlands.Endoscopy.Rigid.Global
