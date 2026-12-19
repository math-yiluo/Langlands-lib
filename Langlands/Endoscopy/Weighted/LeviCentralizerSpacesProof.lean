import Langlands.Endoscopy.Weighted.LeviCentralizerSpaces
import Langlands.Endoscopy.Weighted.RealDualTorusProof

/-! # The Levi section and the barred ellipticity test from coroot equations -/

namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u v w

section Centralizer

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : BasedDatum.{0,0,0}}
  (a : E →ₗ[ℝ] DualDirections B) (R : Submodule ℝ E)

/-- Membership in a centralizer space, unfolded. -/
theorem mem_centralizerSpace {Φ : Set B.Y} {U : Submodule ℝ E} {x : E} :
    x ∈ centralizerSpace B a R Φ U ↔ x ∈ R ∧ ∀ y ∈ Φ, (∀ u ∈ U, a u y = 0) → a x y = 0 :=
  Iff.rfl

/-- Centralizer spaces lie in the base space `R`. -/
theorem centralizerSpace_le (Φ : Set B.Y) (U : Submodule ℝ E) :
    centralizerSpace B a R Φ U ≤ R :=
  fun _ hx => hx.1

/-- Imposing the equations of a larger set of coroots gives a smaller space. -/
theorem centralizerSpace_anti {Φ Ψ : Set B.Y} (h : Φ ⊆ Ψ) (U : Submodule ℝ E) :
    centralizerSpace B a R Ψ U ≤ centralizerSpace B a R Φ U :=
  fun _ hx => ⟨hx.1, fun y hy hU => hx.2 y (h hy) hU⟩

/-- A vector of `U` lying in `R` satisfies every equation that vanishes on `U`. -/
theorem inf_le_centralizerSpace (Φ : Set B.Y) (U : Submodule ℝ E) :
    U ⊓ R ≤ centralizerSpace B a R Φ U :=
  fun x hx => ⟨hx.2, fun _ _ hU => hU x hx.1⟩

/-- Every centralizer space contains the kernel of the coordinate map inside `R`. -/
theorem inf_ker_le_centralizerSpace (Φ : Set B.Y) (U : Submodule ℝ E) :
    R ⊓ LinearMap.ker a ≤ centralizerSpace B a R Φ U := by
  intro x hx
  refine ⟨hx.1, fun y _ _ => ?_⟩
  rw [LinearMap.mem_ker.mp hx.2]
  rfl

/-- The centralizer space depends on `U` only through the equations of `Φ` vanishing on `U`. -/
theorem centralizerSpace_congr {Φ : Set B.Y} {U V : Submodule ℝ E}
    (h : ∀ y ∈ Φ, (∀ u ∈ U, a u y = 0) ↔ (∀ u ∈ V, a u y = 0)) :
    centralizerSpace B a R Φ U = centralizerSpace B a R Φ V := by
  ext x
  simp only [mem_centralizerSpace]
  exact and_congr_right fun _ => forall₂_congr fun y hy => imp_congr_left (h y hy)

/-- An injective family of spaces fixed by the centralizer operation of a finite set of
coroots has a finite index type. -/
theorem finite_of_centralizerSpace_eq {ι : Type*} {Φ : Set B.Y} (hΦ : Φ.Finite)
    {f : ι → Submodule ℝ E} (hf : Function.Injective f)
    (hfix : ∀ i, centralizerSpace B a R Φ (f i) = f i) : Finite ι := by
  have := hΦ.to_subtype
  let g : ι → Set Φ := fun i => {y | ∀ u ∈ f i, a u y = 0}
  refine Finite.of_injective g fun i j hij => hf ?_
  rw [← hfix i, ← hfix j]
  exact centralizerSpace_congr a R fun y hy => Set.ext_iff.mp hij ⟨y, hy⟩

end Centralizer

/-- Inclusion of images reflects to inclusion of subspaces of `R` when the larger
space contains the kernel of the map inside `R`. -/
theorem le_of_map_le_of_inf_ker_le {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) {R U V : Submodule ℝ E}
    (hU : U ≤ R) (hV : V ≤ R) (hker : R ⊓ LinearMap.ker f ≤ V) (h : U.map f ≤ V.map f) :
    U ≤ V := by
  intro x hx
  obtain ⟨v, hv, hfv⟩ := h ⟨x, hx, rfl⟩
  have hxv : x - v ∈ V :=
    hker (Submodule.mem_inf.mpr ⟨R.sub_mem (hU hx) (hV hv),
      LinearMap.mem_ker.mpr (by rw [map_sub, hfv, sub_self])⟩)
  simpa using V.add_mem hxv hv

/-- Finiteness of both Levi sets, inclusion (6), equality (8), the section property of
`forward` and `backward`, and the barred ellipticity test (10) as equality in (6). -/
theorem leviCentralizerSpaces (D B : BasedDatum.{0,0,0}) (E : Type u) (Λ : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    LeviCentralizerSpacesStatement.{u, v, w} D B E Λ := by
  intro X a h
  have hΦ : (Set.range B.datum.coroot).Finite := Set.finite_range _
  have hL : ∀ L, X.aL L ≤ X.aR := fun L =>
    (h.bar L).ge.trans (centralizerSpace_le a X.aR _ _)
  have hε : ∀ q L, X.aε q L ≤ X.aR := fun q L =>
    (h.eps q L).ge.trans (centralizerSpace_le a X.aR _ _)
  have hfwd : ∀ q L, X.aL L ≤ X.aε q (X.forward q L) := fun q L => by
    rw [h.forward q L]
    exact (h.bar L).ge.trans (centralizerSpace_anti a X.aR (h.subsystem q) _)
  have hbwd : ∀ q L, X.aε q L = X.aL (X.backward q L) := fun q L => by
    rw [h.backward q L]
    refine le_antisymm ?_ ?_
    · exact (le_inf le_rfl (hε q L)).trans (inf_le_centralizerSpace a X.aR _ _)
    · exact (centralizerSpace_anti a X.aR (h.subsystem q) _).trans (h.eps q L).le
  have hsec : ∀ q L, X.forward q (X.backward q L) = L := fun q L => by
    apply h.uniqueEps q
    rw [h.forward q, ← hbwd q L, h.eps q L]
  have hell : ∀ q L,
      centerIndex (X.barred L).G ((X.barred L).induced ((X.proj L).project q)) ≠ 0 ↔
        X.aL L = X.aε q (X.forward q L) := fun q L => by
    have key := ((realDualTorus B B).2.2.2 _ (h.diagonalInduced q L)).2 _ (h.diagonal L)
    rw [centerIndex, key, ← h.ambient L, ← h.induced q L]
    refine ⟨fun hle => le_antisymm (hfwd q L) ?_, fun heq => heq ▸ le_rfl⟩
    exact le_of_map_le_of_inf_ker_le a (hε q _) (hL L)
      ((inf_ker_le_centralizerSpace a X.aR _ _).trans (h.bar L).le) hle
  exact ⟨finite_of_centralizerSpace_eq a X.aR hΦ h.uniqueBar h.bar,
    fun q => finite_of_centralizerSpace_eq a X.aR (hΦ.subset (h.subsystem q))
      (h.uniqueEps q) (h.eps q),
    hL, hε, hfwd, hbwd, hsec, hell⟩

end Langlands.Endoscopy.Weighted
