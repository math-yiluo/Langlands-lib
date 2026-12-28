import Langlands.Stabilization.Geometric.LeviStableQuotient

/-! Stable restriction of the single-place span. -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w

namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces
open GeometricTests RegularOrbit

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V}

section Stable
variable {T : GeometricTests ζ V} {B : DistributionBasis ζ V T} (N : B.RegularNormalization)

/-- Read the basis-normalized regular stable orbital sums on the stable quotient. -/
def stableRead (N : B.RegularNormalization) :
    (T.space ⧸ B.stablyNull) →ₗ[ℂ] (ζ.RegularStableClass V → ℂ) :=
  LinearMap.pi fun δ => B.stablyNull.liftQ (B.regularStableSum δ) fun f hf =>
    (B.mem_regularStableKernel f).mp (N.kernel ▸ hf) δ

theorem stableRead_mk (f : T.space) (δ : ζ.RegularStableClass V) :
    stableRead N (B.stablyNull.mkQ f) δ = B.regularStableSum δ f := rfl

theorem stableRead_injective : Function.Injective (stableRead N) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f,rfl⟩ := B.stablyNull.mkQ_surjective x
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ, N.kernel, B.mem_regularStableKernel]
  exact fun δ => congrFun hx δ

end Stable

variable (D : LeviMeasuredPlaces.{u,w} ζ K) (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (c : l.Center Z W)

/-- The full single-place span satisfies both the convergence and the
restricted Hecke conditions. -/
def asCommon (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (c : l.Center Z W) :
    D.places.functions l s →ₗ[ℂ]
      D.commonTests (hecke ζ V hV ((centralHeight W).2.2.2 V) K) :=
  (D.fullTest l s hp hV c).codRestrict _ fun f => (D.places.bounds l s hp hV c f).2.1

variable (B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K))

/-- Restrict to central height and pass to the stable quotient. -/
def stableSpan (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)
    (B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)) :
    D.places.functions l s →ₗ[ℂ]
      ((hecke ζ V hV ((centralHeight W).2.2.2 V) K).space ⧸ B.stablyNull) :=
  (D.stableClass B).comp (D.asCommon l s hp hV c)

theorem stableSpan_eval (f : D.places.functions l s) (b : ↥B.Δ) :
    B.stablyNull.liftQ (B.endoscopic b.val) b.property (D.stableSpan l s hV hp c B f) =
      B.endoscopic b.val ⟨f.val ∘ forgetHeight W V, (D.places.bounds l s hp hV c f).2.1⟩ := rfl

variable {D B} (N : B.RegularNormalization) (C : ∀ δ, D.FactorChoice δ)
    (r : ∀ (δ : ζ.RegularStableClass V) (i : V), ↥(factors δ i) → ℂˣ)
    (hd : ∀ δ (p : Box δ), RegularOrbit.Admissible (ζ := ζ) (V := V) δ p)
    (a : ζ.RegularStableClass V → ℂˣ)
    (hr : ∀ δ (p : FactorChoice.Allowed δ), (C δ).ratio N p = a δ * ∏ i, r δ i (p.val i))

include hd hr in
theorem stableSpan_read (f : D.places.functions l s) (δ : ζ.RegularStableClass V) :
    D.rowValues (I := fun _ => ζ.RegularStableClass V) (regularRows C r) l s f (fun _ => δ) =
      (a δ : ℂ) * stableRead N (D.stableSpan l s hV hp c B f) δ := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  let frame := D.frame ⟨.inl w, hV w⟩
  rw [D.rowValues_eq, ← D.fullClass_values l s hp hV c frame]
  exact regularRows_stableSum C r δ N frame (hd δ) (a δ) (hr δ) (D.fullTest l s hp hV c f)
    (D.places.bounds l s hp hV c f).2.1

include hd hr in
theorem stableSpan_eq_iff (f g : D.places.functions l s) :
    D.stableSpan l s hV hp c B f = D.stableSpan l s hV hp c B g ↔
      ∀ δ, D.rowValues (I := fun _ => ζ.RegularStableClass V) (regularRows C r) l s f
        (fun _ => δ) = D.rowValues (I := fun _ => ζ.RegularStableClass V)
          (regularRows C r) l s g (fun _ => δ) := by
  rw [← (stableRead_injective N).eq_iff, funext_iff]
  refine forall_congr' fun δ => ?_
  have e := stableSpan_read l s hp hV c N C r hd a hr f δ
  have e' := stableSpan_read l s hp hV c N C r hd a hr g δ
  exact ⟨fun h => e.trans ((congrArg ((a δ : ℂ) * ·) h).trans e'.symm),
    fun h => mul_left_cancel₀ (Units.ne_zero (a δ)) (e.symm.trans (h.trans e'))⟩

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
