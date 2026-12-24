import Langlands.Stabilization.Geometric.LocalCentralEpsilon

/-! # The compact modification of the local maps of Arthur III §3 -/

noncomputable section
open Filter Topology
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart

set_option autoImplicit false

universe u v w s t l k a b q

namespace Langlands.Stabilization.Geometric

section Algebra

variable {X : Type a} {H : Type t} {Q : Type b} [AddCommGroup Q] [Module ℂ Q]

/-- Arthur, *A stable trace formula III*, pp. 32–33: the ordinary compact modification. Suppose
that the weighted orbital integrals `I f x` and `IE f x` are written as in [A1, Lemma 4.8] and its
endoscopic analogue,
`I_M(γ, f) = Î_M(γ, f) - ∑_{L ≠ M} Î^L_M(γ, θ_L(f)) - θ_M(f)(γ)`,
where the term of `L = M` is the orbital integral of `θ_M(f)` at `γ`. Suppose that the induction
hypothesis (1.2) gives `Î^{L,E}_M = Î^L_M` and that `θ^E_L(f) = θ_L(f)` for the Levi subgroups
`L ≠ M` (by (1.3) and [A12]). Then the regular difference plus the orbital integral of
`θ^E_M(f) - θ_M(f)` is the difference `Î^E_M(γ, f) - Î_M(γ, f)` of the supplementary forms. -/
theorem compactModification_eq (ev : X → Q →ₗ[ℂ] ℂ) {Λ : Type l} [Fintype Λ]
    {QL : Λ → Type k} (I IE Ihat IhatE : H → X → ℂ) (IL ILE : ∀ L, X → QL L → ℂ)
    (θ θE : ∀ L, H → QL L) (θM θME : H → Q)
    (hI : ∀ f x, I f x = Ihat f x - ∑ L, IL L x (θ L f) - ev x (θM f))
    (hIE : ∀ f x, IE f x = IhatE f x - ∑ L, ILE L x (θE L f) - ev x (θME f))
    (hL : ∀ L x y, ILE L x y = IL L x y) (hθ : ∀ L f, θE L f = θ L f) (f : H) (x : X) :
    IE f x - I f x + ev x (θME f - θM f) = IhatE f x - Ihat f x := by
  rw [hI, hIE, map_sub]
  simp only [hL, hθ]
  ring

/-- Arthur, *A stable trace formula III*, p. 37: the stable compact modification. Suppose that the
stable weighted orbital integral `Sr f x` is written, as in [A12],
`S^G_M(M′, γ′, f) = Ŝ^G_M(M′, γ′, f) - ∑_{L ≠ M} ∑_{L′} ι_{M′}(L, L′) Ŝ^{L̃′}_{M̃′}(γ′, θ̂_L(L′, f)) - θ̂_M(M′, f)(γ′)`,
where the term of `L = M` is the stable orbital integral of `θ̂_M(M′, f)` at `γ′`. Suppose that
`θ̂_L(L′, ·) = 0` for `L′ ≠ L` and that `θ̂_L(L, ·)` factors through the stable image `stab`
(both by (1.3) and [A12]), and that the stable image of `f` vanishes if some datum `L′ = L`
occurs. Then the stable regular value plus the stable orbital integral of `θ̂_M(M′, f)` is the
supplementary form `Ŝ^G_M(M′, γ′, f)`. -/
theorem stableCompactModification_eq (ev : X → Q →ₗ[ℂ] ℂ) [AddCommGroup H] [Module ℂ H]
    {SH : Type q} [AddCommGroup SH] [Module ℂ SH] (stab : H →ₗ[ℂ] SH)
    {Λ : Type l} [Fintype Λ] {E : Λ → Type l} [∀ L, Fintype (E L)] {QL : ∀ L, E L → Type k}
    [∀ L e, AddCommGroup (QL L e)] [∀ L e, Module ℂ (QL L e)]
    (Sr Shat : H → X → ℂ) (weight : ∀ L, E L → ℂ) (SL : ∀ L e, X → QL L e →ₗ[ℂ] ℂ)
    (θ : ∀ L e, H →ₗ[ℂ] QL L e) (θM : H → Q) (IsLevi : ∀ L, E L → Prop)
    (hS : ∀ f x, Sr f x = Shat f x - ∑ L, ∑ e, weight L e * SL L e x (θ L e f) - ev x (θM f))
    (hθ : ∀ L e, ¬ IsLevi L e → θ L e = 0)
    (hθL : ∀ L e, IsLevi L e → ∃ Θ : SH →ₗ[ℂ] QL L e, θ L e = Θ ∘ₗ stab)
    (f : H) (unstable : ∀ L e, IsLevi L e → stab f = 0) (x : X) :
    Sr f x + ev x (θM f) = Shat f x := by
  have h0 : ∀ L e, θ L e f = 0 := fun L e => by
    by_cases hL : IsLevi L e
    · obtain ⟨Θ, hΘ⟩ := hθL L e hL
      rw [hΘ, LinearMap.comp_apply, unstable L e hL, map_zero]
    · rw [hθ L e hL, LinearMap.zero_apply]
  rw [hS, Finset.sum_eq_zero fun L _ => Finset.sum_eq_zero fun e _ => by
    rw [h0 L e, map_zero, mul_zero]]
  ring

/-- Boundedness of the corrected regular values from the bounded support of the supplementary
forms (Arthur, *A stable trace formula III*, pp. 33 and 37, from [A1, Lemma 4.4] and [A12]): if
the regular values `Φ f` corrected by the orbital integrals of `κ f` are the values `D f` and these
vanish at the classes outside a compact set, so do the corrected values. -/
theorem bounded_of_compactModification {Y : Type s} [TopologicalSpace Y] {S : Set X}
    (p : S → Y) (ev : X → Q →ₗ[ℂ] ℂ) (Φ : H → X → ℂ) (κ : H → Q) (D : H → X → ℂ)
    (hD : ∀ f x, Φ f x + ev x (κ f) = D f x)
    (hb : ∀ f, ∃ K : Set Y, IsCompact K ∧ ∀ j : S, D f j.val ≠ 0 → p j ∈ K) :
    ∀ f, ∃ K : Set Y, IsCompact K ∧ ∀ j : S, Φ f j.val + ev j.val (κ f) ≠ 0 → p j ∈ K := by
  intro f
  obtain ⟨K, hK, hKf⟩ := hb f
  exact ⟨K, hK, fun j hj => hKf j (by rwa [← hD])⟩


variable (X H Q) in
/-- The inputs of the ordinary compact modification at a place (Arthur, *A stable trace formula
III*, pp. 32–33), as in `compactModification_eq`: the weighted orbital integrals `I`, `IE` and
the supplementary forms `Ihat`, `IhatE` of [A1, Lemma 4.8] and [A12] at the regular elements of
`X`, the lower supplementary forms `IL`, `ILE` of the Levi subgroups `L ≠ M` in `Λ` with the maps
`θ`, `θE` into their test spaces, the almost compact classes `θM`, `θME` of `M` with their orbital
integrals `ev`, the two decompositions, the induction hypothesis (1.2) for the lower forms and
the equality `θE = θ` for `L ≠ M`. -/
structure OrdinaryCompactModification [AddCommGroup H] [Module ℂ H]
    (ev : X → Q →ₗ[ℂ] ℂ) where
  /-- The Levi subgroups `L ≠ G` that contain `M` properly. -/
  Λ : Type l
  [instΛ : Fintype Λ]
  /-- The test space of `L`. -/
  QL : Λ → Type k
  /-- The ordinary weighted orbital integral. -/
  I : H → X → ℂ
  /-- The endoscopic weighted orbital integral. -/
  IE : H → X → ℂ
  /-- The ordinary supplementary form. -/
  Ihat : H → X → ℂ
  /-- The endoscopic supplementary form. -/
  IhatE : H → X → ℂ
  /-- The ordinary lower supplementary forms. -/
  IL : ∀ L, X → QL L → ℂ
  /-- The endoscopic lower supplementary forms. -/
  ILE : ∀ L, X → QL L → ℂ
  /-- The maps `θ_L`. -/
  θ : ∀ L, H → QL L
  /-- The maps `θ^E_L`. -/
  θE : ∀ L, H → QL L
  /-- The almost compact class `θ_M(f)`. -/
  θM : H →ₗ[ℂ] Q
  /-- The almost compact class `θ^E_M(f)`. -/
  θME : H →ₗ[ℂ] Q
  decomp : ∀ f x, I f x = Ihat f x - ∑ L, IL L x (θ L f) - ev x (θM f)
  decompE : ∀ f x, IE f x = IhatE f x - ∑ L, ILE L x (θE L f) - ev x (θME f)
  lower : ∀ L x y, ILE L x y = IL L x y
  theta : ∀ L f, θE L f = θ L f

attribute [instance] OrdinaryCompactModification.instΛ

/-- The correction `θ^E_M(f) - θ_M(f)` of the ordinary compact modification. -/
def OrdinaryCompactModification.correction [AddCommGroup H] [Module ℂ H]
    {ev : X → Q →ₗ[ℂ] ℂ} (m : OrdinaryCompactModification.{t,l,k,a,b} X H Q ev) : H →ₗ[ℂ] Q :=
  m.θME - m.θM

/-- The supplementary difference `ε̂_M(f, γ) = Î^E_M(γ, f) - Î_M(γ, f)`. -/
def OrdinaryCompactModification.supplementary [AddCommGroup H] [Module ℂ H]
    {ev : X → Q →ₗ[ℂ] ℂ} (m : OrdinaryCompactModification.{t,l,k,a,b} X H Q ev) : H → X → ℂ :=
  fun f x => m.IhatE f x - m.Ihat f x

/-- `compactModification_eq` for the data `m`. -/
theorem OrdinaryCompactModification.add_eval_correction [AddCommGroup H] [Module ℂ H]
    {ev : X → Q →ₗ[ℂ] ℂ} (m : OrdinaryCompactModification.{t,l,k,a,b} X H Q ev) (f : H) (x : X) :
    m.IE f x - m.I f x + ev x (m.correction f) = m.supplementary f x :=
  compactModification_eq ev m.I m.IE m.Ihat m.IhatE m.IL m.ILE m.θ m.θE m.θM m.θME m.decomp
    m.decompE m.lower m.theta f x

variable (X H Q) in
/-- The inputs of the stable compact modification at a place (Arthur, *A stable trace formula
III*, p. 37), as in `stableCompactModification_eq`: the stable weighted orbital integral `Sr` and
the supplementary form `Shat` of [A12] at the regular elements of `X`, the stable image `stab`,
the Levi subgroups `L ≠ M` in `Λ` with the data `E L`, the coefficients `weight`, the lower stable
supplementary forms `SL` and the maps `θ` into their test spaces, the almost compact class `θM`
with its stable orbital integrals `ev`, the decomposition, the vanishing of `θ` for `L′ ≠ L`
and the factorization through `stab` for `L′ = L`. -/
structure StableCompactModification [AddCommGroup H] [Module ℂ H]
    (ev : X → Q →ₗ[ℂ] ℂ) where
  /-- The space of stable images of the tests. -/
  SH : Type q
  [instSH : AddCommGroup SH]
  [instSHm : Module ℂ SH]
  /-- The stable image `f ↦ f^G`. -/
  stab : H →ₗ[ℂ] SH
  /-- The Levi subgroups `L ≠ G` that contain `M` properly. -/
  Λ : Type l
  [instΛ : Fintype Λ]
  /-- The endoscopic data `E_{M′}(L)`. -/
  E : Λ → Type l
  [instE : ∀ L, Fintype (E L)]
  /-- The stable test space of `L̃′`. -/
  QL : ∀ L, E L → Type k
  [instQL : ∀ L e, AddCommGroup (QL L e)]
  [instQLm : ∀ L e, Module ℂ (QL L e)]
  /-- The stable weighted orbital integral. -/
  Sr : H → X → ℂ
  /-- The stable supplementary form. -/
  Shat : H → X → ℂ
  /-- The coefficients `ι_{M′}(L, L′)`. -/
  weight : ∀ L, E L → ℂ
  /-- The lower stable supplementary forms. -/
  SL : ∀ L e, X → QL L e →ₗ[ℂ] ℂ
  /-- The maps `θ_L(L′, ·)`. -/
  θ : ∀ L e, H →ₗ[ℂ] QL L e
  /-- The almost compact class `θ_M(M′, f)`. -/
  θM : H →ₗ[ℂ] Q
  /-- The endoscopic datum `L′` is `L` itself. -/
  IsLevi : ∀ L, E L → Prop
  decomp : ∀ f x, Sr f x = Shat f x - ∑ L, ∑ e, weight L e * SL L e x (θ L e f) - ev x (θM f)
  vanish : ∀ L e, ¬ IsLevi L e → θ L e = 0
  factor : ∀ L e, IsLevi L e → ∃ Θ : SH →ₗ[ℂ] QL L e, θ L e = Θ ∘ₗ stab

attribute [instance] StableCompactModification.instSH StableCompactModification.instSHm
  StableCompactModification.instΛ StableCompactModification.instE StableCompactModification.instQL
  StableCompactModification.instQLm

/-- The tests whose stable image vanishes whenever some datum `L′ = L` occurs: the tests to which
the stable compact modification applies (`f^G = 0` if `M′ = M`). -/
def StableCompactModification.Admissible [AddCommGroup H] [Module ℂ H]
    {ev : X → Q →ₗ[ℂ] ℂ} (m : StableCompactModification.{t,l,k,a,b,q} X H Q ev) (f : H) : Prop :=
  ∀ L e, m.IsLevi L e → m.stab f = 0

/-- `stableCompactModification_eq` for the data `m`. -/
theorem StableCompactModification.add_eval_θM [AddCommGroup H] [Module ℂ H]
    {ev : X → Q →ₗ[ℂ] ℂ} (m : StableCompactModification.{t,l,k,a,b,q} X H Q ev) {f : H}
    (hf : m.Admissible f) (x : X) :
    m.Sr f x + ev x (m.θM f) = m.Shat f x :=
  stableCompactModification_eq ev m.stab m.Sr m.Shat m.weight m.SL m.θ m.θM m.IsLevi m.decomp
    m.vanish m.factor f hf x

end Algebra

section Central

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {B : Type v} [AddCommGroup B]
  {D : HeightChart M B} {ι : Type w} {Z : Subgroup M} {ζ : Z →* Circle}
  {Y : Type s} [TopologicalSpace Y]

/-- Arthur, *A stable trace formula III*, Proposition 3.1 with Corollary 3.2, (3.8) and (3.9), at
a place with a central character. The inputs are those of `centralEpsilon_construction`, except
that the boundedness of the corrected regular values is replaced by the values `Dc f` of the
supplementary forms (`Î^E_M(γ, f) - Î_M(γ, f)`, or `Ŝ^G_M(M′, γ′, f)`): the regular values `Φ f`
corrected by the orbital integrals of `κ f` (`θ^E_M(f) - θ_M(f)`, or `θ̂_M(M′, f)`) are the values
`Dc f`, and these vanish outside a compact set of classes. Then, besides the conclusions of
`centralEpsilon_construction`, `ε f = ε̂ - κ f` for a class `ε̂` that comes from the tests with
compact support modulo the center and whose orbital integrals are the values `Dc f`. -/
theorem centralEpsilon_compactModification [SMul Z ι] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] (O : OrbitalChart D ι) (hZ : IsCentralTranslation O Z ζ)
    {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i) {p : S → Y}
    (P : OrbitalSpace (centralCompactTests O Z ζ S) p)
    {hY : Y → B} (hloc : IsLocallyConstant hY) (hht : ∀ j : S, O.ht j = hY (p j))
    (hfin : ∀ c, FiniteDimensional ℂ (LocalTests (centralCompactTests O Z ζ S) (classFilter p c)))
    (g : Y → Dist (centralCompactTests O Z ζ S) →ₗ[ℂ] Dist (centralCompactTests O Z ζ S))
    (hg : ∀ c, IsGerm (centralCompactTests O Z ζ S) (classFilter p c) (g c))
    {H : Type t} [AddCommGroup H] [Module ℂ H] (Φ : H →ₗ[ℂ] (ι → ℂ))
    (hΦ : ∀ f (z : Z) i, Φ f (z • i) = (ζ z : ℂ)⁻¹ * Φ f i)
    (κ : H →ₗ[ℂ] (centralTests O Z ζ).Q)
    (δ : ∀ c, H → geometricAt (centralCompactTests O Z ζ S) (classFilter p c) →ₗ[ℂ] ℂ)
    (expansion : ∀ f c, ∀ᶠ j in classFilter p c, Φ f j.val = δ c f (germAt (hg c) j))
    (Dc : H → ι → ℂ) (hD : ∀ f i, Φ f i + (centralTests O Z ζ).eval i (κ f) = Dc f i)
    (hb : ∀ f, ∃ K : Set Y, IsCompact K ∧ ∀ j : S, Dc f j.val ≠ 0 → p j ∈ K) :
    (∃! ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, ∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) ∧
    ∀ ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, (∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) →
      (∀ f, ∃ c : (centralCompactTests O Z ζ S).Q,
        ε f = centralCompactToCentral O hZ hS c - κ f ∧
        ∀ i, (centralTests O Z ζ).eval i (centralCompactToCentral O hZ hS c) = Dc f i) ∧
      ∀ f c (τ : geometricAt (centralCompactTests O Z ζ S) (classFilter p c)),
        τ.1 (centralComponent O S (hY c) (ε f)) = δ c f τ := by
  obtain ⟨h₁, h₂⟩ := centralEpsilon_construction O hZ hS P hloc hht hfin g hg Φ hΦ κ δ expansion
    (bounded_of_compactModification p (centralTests O Z ζ).eval (fun f => Φ f) (fun f => κ f)
      Dc hD hb)
  refine ⟨h₁, fun ε hε => ⟨fun f => ?_, (h₂ ε hε).2⟩⟩
  obtain ⟨c, hc⟩ := (h₂ ε hε).1 f
  refine ⟨c, by rw [hc, add_sub_cancel_right], fun i => ?_⟩
  rw [hc, map_add, hε, hD]

/-- Proposition 3.1(a) with (3.8) at a place: `centralEpsilon_compactModification` for the regular
difference `Φ f = IE f - I f` of ordinary compact modification data `m`, with the correction
`κ = θ^E_M - θ_M` and the supplementary difference `Î^E_M(·, f) - Î_M(·, f)` of bounded
support. -/
theorem centralEpsilon_ordinaryCompactModification [SMul Z ι] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (O : OrbitalChart D ι)
    (hZ : IsCentralTranslation O Z ζ)
    {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i) {p : S → Y}
    (P : OrbitalSpace (centralCompactTests O Z ζ S) p)
    {hY : Y → B} (hloc : IsLocallyConstant hY) (hht : ∀ j : S, O.ht j = hY (p j))
    (hfin : ∀ c, FiniteDimensional ℂ (LocalTests (centralCompactTests O Z ζ S) (classFilter p c)))
    (g : Y → Dist (centralCompactTests O Z ζ S) →ₗ[ℂ] Dist (centralCompactTests O Z ζ S))
    (hg : ∀ c, IsGerm (centralCompactTests O Z ζ S) (classFilter p c) (g c))
    {H : Type t} [AddCommGroup H] [Module ℂ H] (Φ : H →ₗ[ℂ] (ι → ℂ))
    (hΦ : ∀ f (z : Z) i, Φ f (z • i) = (ζ z : ℂ)⁻¹ * Φ f i)
    (δ : ∀ c, H → geometricAt (centralCompactTests O Z ζ S) (classFilter p c) →ₗ[ℂ] ℂ)
    (expansion : ∀ f c, ∀ᶠ j in classFilter p c, Φ f j.val = δ c f (germAt (hg c) j))
    (m : OrdinaryCompactModification.{t,l,k,w,_} ι H (centralTests O Z ζ).Q
      (centralTests O Z ζ).eval)
    (hΦI : ∀ f i, Φ f i = m.IE f i - m.I f i)
    (hb : ∀ f, ∃ K : Set Y, IsCompact K ∧ ∀ j : S, m.supplementary f j.val ≠ 0 → p j ∈ K) :
    (∃! ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, ∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) ∧
    ∀ ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, (∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) →
      (∀ f, ∃ c : (centralCompactTests O Z ζ S).Q,
        ε f = centralCompactToCentral O hZ hS c - m.correction f ∧
        ∀ i, (centralTests O Z ζ).eval i (centralCompactToCentral O hZ hS c) =
          m.supplementary f i) ∧
      ∀ f c (τ : geometricAt (centralCompactTests O Z ζ S) (classFilter p c)),
        τ.1 (centralComponent O S (hY c) (ε f)) = δ c f τ :=
  centralEpsilon_compactModification O hZ hS P hloc hht hfin g hg Φ hΦ m.correction δ expansion
    m.supplementary (fun f i => by rw [hΦI]; exact m.add_eval_correction f i) hb

/-- Proposition 3.1(b), (b′) with (3.9) at a place: `centralEpsilon_compactModification` for the
stable regular values `Φ f = Sr f` of stable compact modification data `m` on admissible tests,
with the correction `κ = θ_M(M′, ·)` and the supplementary form `Ŝ^G_M(M′, ·, f)` of bounded
support. -/
theorem centralEpsilon_stableCompactModification [SMul Z ι] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (O : OrbitalChart D ι)
    (hZ : IsCentralTranslation O Z ζ)
    {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i) {p : S → Y}
    (P : OrbitalSpace (centralCompactTests O Z ζ S) p)
    {hY : Y → B} (hloc : IsLocallyConstant hY) (hht : ∀ j : S, O.ht j = hY (p j))
    (hfin : ∀ c, FiniteDimensional ℂ (LocalTests (centralCompactTests O Z ζ S) (classFilter p c)))
    (g : Y → Dist (centralCompactTests O Z ζ S) →ₗ[ℂ] Dist (centralCompactTests O Z ζ S))
    (hg : ∀ c, IsGerm (centralCompactTests O Z ζ S) (classFilter p c) (g c))
    {H : Type t} [AddCommGroup H] [Module ℂ H] (Φ : H →ₗ[ℂ] (ι → ℂ))
    (hΦ : ∀ f (z : Z) i, Φ f (z • i) = (ζ z : ℂ)⁻¹ * Φ f i)
    (δ : ∀ c, H → geometricAt (centralCompactTests O Z ζ S) (classFilter p c) →ₗ[ℂ] ℂ)
    (expansion : ∀ f c, ∀ᶠ j in classFilter p c, Φ f j.val = δ c f (germAt (hg c) j))
    (m : StableCompactModification.{t,l,k,w,_,q} ι H (centralTests O Z ζ).Q
      (centralTests O Z ζ).eval)
    (hΦS : ∀ f i, Φ f i = m.Sr f i) (hadm : ∀ f, m.Admissible f)
    (hb : ∀ f, ∃ K : Set Y, IsCompact K ∧ ∀ j : S, m.Shat f j.val ≠ 0 → p j ∈ K) :
    (∃! ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, ∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) ∧
    ∀ ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, (∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) →
      (∀ f, ∃ c : (centralCompactTests O Z ζ S).Q,
        ε f = centralCompactToCentral O hZ hS c - m.θM f ∧
        ∀ i, (centralTests O Z ζ).eval i (centralCompactToCentral O hZ hS c) = m.Shat f i) ∧
      ∀ f c (τ : geometricAt (centralCompactTests O Z ζ S) (classFilter p c)),
        τ.1 (centralComponent O S (hY c) (ε f)) = δ c f τ :=
  centralEpsilon_compactModification O hZ hS P hloc hht hfin g hg Φ hΦ m.θM δ expansion m.Shat
    (fun f i => by rw [hΦS]; exact m.add_eval_θM (hadm f) i) hb

end Central

end Langlands.Stabilization.Geometric
