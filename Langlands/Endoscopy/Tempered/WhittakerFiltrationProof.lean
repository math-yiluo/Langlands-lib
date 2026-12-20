import Langlands.Endoscopy.Tempered.WhittakerFiltrationStatement
import Langlands.Endoscopy.Tempered.BracketPhaseProof
import Langlands.Endoscopy.Generic.CompactStabilityProof

/-! # Construction of the compact Whittaker characters

`WhittakerCoordinates.compactType` extends the Whittaker character from the
positive factor to the compact group, trivially on the opposite factor; the
commutator calculation shows that this is a character (compare Varma, *On a
result of Moeglin and Waldspurger in residual characteristic 2*, Lemma 6).
`whittakerFiltration` proves `WhittakerFiltrationStatement` by combining these
compact types with `bracketPhase` and `Generic.compactStability`. -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Generic HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter MeasureTheory

namespace WhittakerCoordinates

variable {G : Type*} [Group G] [TopologicalSpace G]
  {U : Subgroup G} {χ : U →* ℂˣ} {P : Subgroup G} {K : OpenSubgroup G} {a : G}
  {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
  {e : OpenPartialHomeomorph Y G} {L M Z J : AddSubgroup Y}
  {b : Y →+ Y →+ Y} {α : AddChar Y ℂˣ}
  (h : WhittakerCoordinates U χ P K a e L M Z J b α)

include h

private theorem coordinates {g : G} (hg : g ∈ K) :
    ∃ m ∈ L, g = a * e m * a⁻¹ := by
  have h' : a * (a⁻¹ * g * a) * a⁻¹ ∈ K := by simpa [mul_assoc] using hg
  obtain ⟨m, hm, he⟩ := (h.image _).mp h'
  exact ⟨m, hm, by rw [he]; group⟩

/-- The deep comparison and the bracket dual lattice kill the positive
factor of every commutator, before a character of the full group is chosen. -/
private theorem commutator {g k : G} (hg : g ∈ K) (hk : k ∈ K)
    (u : U) (p : P) (hu : u.val ∈ K) (hp : p.val ∈ K)
    (he : u.val * p.val = g * k * g⁻¹ * k⁻¹) : χ u = 1 := by
  obtain ⟨m, hm, rfl⟩ := h.coordinates hg
  obtain ⟨x, hx, rfl⟩ := h.coordinates hk
  obtain ⟨l, hl, hll⟩ := h.half m hm
  have hm' : m ∈ M := hll ▸ M.add_mem hl hl
  obtain ⟨y, _, v, hv, hy', hv', hd, _, herr⟩ := h.linearize m hm' x hx
  have hb := (h.dual m).mpr ((le_sup_left : L ≤ L ⊔ Z) hm) x hx
  have hv1 := h.error _ herr
  rw [AddChar.map_sub_eq_div, hb, div_one] at hv1
  have hd' := h.deep v hv hd u p hu hp (by rw [he, hv', hy']; group)
  exact inv_eq_one.mp (hd'.trans hv1)

private theorem character :
    ∃ η : K →* ℂˣ, ∀ (k : K) (u : U) (p : P), u.val ∈ K → p.val ∈ K →
      k.val = u.val * p.val → η k = χ u := by
  choose v r hv hr hvr using h.factor
  let f (k : K) := χ (v k)
  have hf (k : K) (u : U) (p : P) (hu : u.val ∈ K) (hp : p.val ∈ K)
      (he : k.val = u.val * p.val) : f k = χ u := by
    have hx := h.commutator K.one_mem K.one_mem (u⁻¹ * v k) (r k * p⁻¹)
      (K.mul_mem (K.inv_mem hu) (hv k)) (K.mul_mem (hr k) (K.inv_mem hp)) (by
        change ((u.val)⁻¹ * (v k).val) * ((r k).val * p.val⁻¹) = _
        rw [mul_assoc, ← mul_assoc (v k).val, ← hvr, he]
        group)
    rw [map_mul, map_inv, inv_mul_eq_one] at hx
    exact hx.symm
  have h1 : f 1 = 1 := (hf 1 1 1 K.one_mem K.one_mem (one_mul (1 : G)).symm).trans
    (map_one χ)
  have hmul (k l : K) : f (k*l) = f k * f l := by
    let g := (v l).val⁻¹
    let p := (r k).val
    have hg : g ∈ K := K.inv_mem (hv l)
    have hp : p ∈ K := hr k
    have hc := K.mul_mem (K.mul_mem (K.mul_mem hg hp) (K.inv_mem hg)) (K.inv_mem hp)
    obtain ⟨u, q, hu, hq, he⟩ := h.factor ⟨_, hc⟩
    change g * p * g⁻¹ * p⁻¹ = u.val * q.val at he
    have hu1 := h.commutator hg hp u q hu hq he.symm
    rw [hf (k*l) (v k * v l * u) (q * r k * r l)
      (K.mul_mem (K.mul_mem (hv k) (hv l)) hu)
      (K.mul_mem (K.mul_mem hq (hr k)) (hr l)) ?_]
    · rw [map_mul, map_mul, hu1, mul_one]
    · change k.val * l.val = (v k).val * (v l).val * u.val * (q.val * (r k).val * (r l).val)
      rw [hvr k, hvr l, mul_assoc _ u.val, mul_assoc q.val, ← mul_assoc u.val, ← he]
      unfold g p
      group
  exact ⟨⟨⟨f, h1⟩, hmul⟩, hf⟩

variable [IsTopologicalGroup G]

/-- Every preimage in the compact group is compact. This follows by writing
it as the product of the corresponding compact sets of factors. -/
private theorem compact_preimage (hu : IsClosed (U : Set G)) (hp : IsClosed (P : Set G))
    {w : U → ℂ} (hw : IsLocallyConstant w) (f : G → ℂ)
    (hf : ∀ (u : U) (p : P), u.val ∈ K → p.val ∈ K → f (u.val * p.val) = w u)
    (s : Set ℂ) : IsCompact ((K : Set G) ∩ f ⁻¹' s) := by
  let A := (Subtype.val : U → G) ⁻¹' (K : Set G) ∩ w ⁻¹' s
  let B := (Subtype.val : P → G) ⁻¹' (K : Set G)
  have hc : IsClosed (w ⁻¹' s) := ⟨hw sᶜ⟩
  have hA : IsCompact A :=
    (hu.isClosedEmbedding_subtypeVal.isCompact_preimage h.compactGroup).inter_right hc
  have hB : IsCompact B := hp.isClosedEmbedding_subtypeVal.isCompact_preimage h.compactGroup
  let m (x : U × P) := x.1.val * x.2.val
  have hm : Continuous m :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have he : (K : Set G) ∩ f ⁻¹' s = m '' (A ×ˢ B) := by
    ext g
    constructor
    · rintro ⟨hg, hs⟩
      obtain ⟨u, p, huk, hpk, he⟩ := h.factor ⟨g, hg⟩
      change g = u.val * p.val at he
      change f g ∈ s at hs
      rw [he, hf u p huk hpk] at hs
      exact ⟨(u,p), ⟨⟨huk, hs⟩, hpk⟩, he.symm⟩
    · rintro ⟨⟨u,p⟩, ⟨⟨huk, hs⟩, hpk⟩, rfl⟩
      refine ⟨K.mul_mem huk hpk, ?_⟩
      change f (u.val * p.val) ∈ s
      rwa [hf u p huk hpk]
  rw [he]
  exact (hA.prod hB).image hm

variable [T2Space G] [MeasurableSpace G]

/-- The inverse character, normalized by Haar volume and extended by zero,
is a test function. The resulting compact type realizes the bracket chart. -/
theorem compactType (μ : Measure G) (hu : IsClosed (U : Set G)) (hp : IsClosed (P : Set G))
    (hχ : IsLocallyConstant χ) :
    ∃ C : CompactType μ, C.K = K ∧ C.Factored U χ P ∧ BracketChart C a e L M Z J b α := by
  classical
  obtain ⟨η, hη⟩ := h.character
  let c := (μ.real (K : Set G) : ℂ)⁻¹
  let f (g : G) := if hg : g ∈ K then c * (η ⟨g, hg⟩ : ℂ)⁻¹ else 0
  have hf (u : U) (p : P) (hu : u.val ∈ K) (hp : p.val ∈ K) :
      f (u.val * p.val) = c * (χ u : ℂ)⁻¹ := by
    unfold f
    have hmem : u.val * p.val ∈ K := K.mul_mem hu hp
    rw [dite_eq_left hmem, hη ⟨_, hmem⟩ u p hu hp rfl]
  have hoff (g : G) (hg : g ∉ K) : f g = 0 := dite_eq_right hg
  have hlc : IsLocallyConstant f := by
    intro s
    have hs := h.compact_preimage hu hp (hχ.comp (fun z : ℂˣ => c * (z : ℂ)⁻¹)) f hf sᶜ
    by_cases h0 : 0 ∈ s
    · have he : f ⁻¹' s = ((K : Set G) ∩ f ⁻¹' sᶜ)ᶜ := by
        ext g
        by_cases hg : g ∈ K
        · simp [hg]
        · simp [hg, hoff _ hg, h0]
      rw [he]
      exact hs.isClosed.isOpen_compl
    · have he : f ⁻¹' s = (K : Set G) ∩ ((K : Set G) ∩ f ⁻¹' sᶜ)ᶜ := by
        ext g
        by_cases hg : g ∈ K
        · simp [hg]
        · simp [hg, hoff _ hg, h0]
      rw [he]
      exact K.isOpen.inter hs.isClosed.isOpen_compl
  have hcs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact h.compactGroup
      (fun g hg => by_contra fun hnot => hg (hoff g hnot))
  let C : CompactType μ :=
    { K := K, compact := h.compactGroup, η := η, f := ⟨f, hlc, hcs⟩
      on_group := fun k => dite_eq_left k.property
      off_group := hoff }
  refine ⟨C, rfl, ⟨h.factor, ?_, ?_⟩, ⟨h.isOpen, h.compact, h.half, h.skew, h.dual,
    h.error, h.inverse, h.image, ?_, h.linearize⟩⟩
  · intro u huk
    exact hη _ u 1 huk K.one_mem (mul_one u.val).symm
  · intro p hpk
    exact (hη _ 1 p K.one_mem hpk (one_mul p.val).symm).trans (map_one χ)
  · intro x hx hd k hk
    obtain ⟨u, p, huk, hpk, he⟩ := h.factor k
    change (η k)⁻¹ = α x
    rw [hη k u p huk hpk he]
    exact h.deep x hx hd u p huk hpk (he.symm.trans hk)

end WhittakerCoordinates

private theorem chooseEventually {X : Type*} {R : ℕ → X → Prop}
    (h : ∀ᶠ n in atTop, ∃ x, R n x) : ∃ f : ℕ → X, ∀ᶠ n in atTop, R n (f n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  choose f hf using (fun n => hN (max N n) (le_max_left _ _))
  refine ⟨f, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [max_eq_right hn] using hf n

private theorem allNested {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {μ : Measure G} (C : ℕ → CompactType μ) (U P : Subgroup G)
    (h : ∀ᶠ n in atTop, (C n).Nested (C (n+1)) U P) :
    ∀ᶠ n in atTop, ∀ m ≥ n, (C n).Nested (C m) U P := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with n hn m hm
  induction hm with
  | refl => exact ⟨fun _ => id, fun _ => id⟩
  | @step m hle ih =>
    have hs := hN m (hn.trans hle)
    exact ⟨fun u => (hs.1 u) ∘ (ih.1 u), fun p => (ih.2 p) ∘ (hs.2 p)⟩

universe g f y

/-- The compact characters are constructed level by level from the two
factors. The bracket criterion gives both the phase comparison and the
intertwining bound used by compact stability. -/
theorem whittakerFiltration : WhittakerFiltrationStatement.{g,f,y} := by
  intro G _ _ _ _ _ _ _ _ μ _ U χ P K F _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY e x D d L t
    hB hu hp hχ ho hc ht hpatch hpos hneg hlevels
  have := IsModuleTopology.isTopologicalAddGroup F Y
  let L' n := scaledSubgroup L (t n)
  have htypes : ∀ᶠ n in atTop, ∃ C : CompactType μ,
      C.K = K n ∧ C.Factored U χ P ∧
      (∀ u : U, u.val ∈ K (n+1) → C.Intertwines u.val → u.val ∈ C.K) ∧
      ∃ a : G, CommonPhase.{g,y,y} e (L' n)
        (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph a) C.f)
        (fun y => (dY.measure.real (L' n : Set Y) : ℂ)⁻¹ *
          pairingCharacter ψ β (-((t n ^ 2)⁻¹ • x)) y) := by
    filter_upwards [hlevels] with n h
    obtain ⟨_, _, hvol, a, M, Z, J, b, q, hcoord, hq, hz, hnext⟩ := h
    obtain ⟨C, he, hf, hchart⟩ := hcoord.compactType μ hu hp hχ
    obtain ⟨hphase, _, hdetect⟩ := bracketPhase C a e _ M Z J b _ hchart
    refine ⟨C, he, hf, ?_, a, ?_⟩
    · intro u huk hi
      obtain ⟨m, hm, hfix, hm'⟩ := hnext u huk
      rw [hm'] at hi ⊢
      exact hdetect q hq hz m hm hfix hi
    · rw [he, hvol] at hphase
      exact hphase
  obtain ⟨C, hC⟩ := chooseEventually htypes
  have hsucc : ∀ᶠ n in atTop, (C (n+1)).K = K (n+1) :=
    (tendsto_add_atTop_nat 1).eventually (hC.mono fun _ h => h.1)
  have hnested : ∀ᶠ n in atTop, (C n).Nested (C (n+1)) U P := by
    filter_upwards [hC, hsucc, hlevels] with n h h' hl
    unfold CompactType.Nested
    rw [h.1, h']
    exact ⟨hl.1, hl.2.1⟩
  obtain ⟨happ, hstable, _⟩ := compactStability μ C U χ P
    (fun u => (hC.and (hpos u)).mono fun n h => by rw [h.1.1]; exact h.2)
    (fun H => (hC.and (hneg H)).mono fun n h => by rw [h.1.1]; exact h.2)
    (by
      filter_upwards [hC, hsucc, allNested C U P hnested] with n h h' hnest
      refine ⟨h.2.1, hnest, ?_⟩
      rw [h']
      exact h.2.2.1)
  exact ⟨C, L, t, happ, hstable, ho, hc, ht, hpatch, hC.mono fun _ h => h.2.2.2⟩

end Langlands.Endoscopy.Tempered
