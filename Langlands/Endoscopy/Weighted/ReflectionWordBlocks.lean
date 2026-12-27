import Langlands.Endoscopy.Weighted.SignedReflectionComparison

/-! # Rank-one and adjacent blocks at a simple direction -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.SignedAction.Words
open Principal Adjacent Matrix
open scoped MatrixGroups

variable {G Γ : Type} [Group G] [Group Γ] {I U V J E O : Type*} [Field E]
  [CommGroup U] [CommGroup V] [Fintype I] [Group J] [MulDistribMulAction G J]
  {X : TorusComplex G U V} {a : G →* MulAut Eˣ} {s : RootSigns G I}
  {L : SignedAction Γ s} {r : s.Coordinates a X} {j : U →* J} {n m : G → J}
  {g : J} {v : V} {A B : I → Eˣ} {w : L.Words r j n m g v A B} {l : I → Bool}
  {h : G} {i : I} {P : w.ChamberWords l}

theorem unit_power [IsAlgClosed E] {k : ℕ} (hk : 0 < k) (z : Eˣ) : ∃ y : Eˣ, y ^ k = z := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (z : E) hk
  have hn : y ≠ 0 := fun he => z.ne_zero (by rw [← hy,he,zero_pow hk.ne'])
  exact ⟨Units.mk0 y hn,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hy)⟩

theorem tuple_power [IsAlgClosed E] {k : ℕ} (hk : 0 < k) (z : O → Eˣ) :
    ∃ y : O → Eˣ, y ^ k = z := by
  choose y hy using fun i => unit_power hk (z i)
  exact ⟨y,funext fun i => by rw [Pi.pow_apply,hy]⟩

/-- A direction at which both words can be compared using one tuple of
rank-one parameters. -/
structure PointBlock (P : w.ChamberWords l) (h : G) (i : I) (O : Type*) where
  block : ReflectionBlock X h (O → Eˣ)
  single : ∀ b, (s.reorient l).neg h b = true ↔ b = i
  back : s.back h i = i
  scalar : ∀ u, a h u = u
  diagonal : block.Diagonal (r.reorient l) i
  parameter : block.WordParameter j v (P.first h) (g * P.second h * (h • g)⁻¹)

/-- Matrix lifts for the negative side, with the distinguished coroot
parametrized relative to the new chamber. -/
structure NegativeBlock (P : w.ChamberWords l) (h : G) (i : I) (R : Adjacent U (O → Eˣ))
    (δ : Eˣ →* (O → Eˣ)) where
  single : ∀ b, (s.reorient l).neg h b = true ↔ b = i
  back : s.back h i = i
  scalar : ∀ u, a h u = u
  diagonal : ∀ u, (r.reorient l).coroot i u = R.highest (δ u)
  sign : δ (-1) = fun _ => -1
  φ : (O → SL(3,E)) →* J
  matrix : R.Matrices j φ
  c : O → Eˣ
  ambient : P.first h = φ (fun _ => FoldedLift.longest E)
  inner : g * P.second h * (h • g)⁻¹ = φ (fun j => FoldedLift.corner
    (FoldedLift.rescale ![c j,1] (FoldedLift.reflection E)))

variable {R : Adjacent U (O → Eˣ)} {S : Adjacent V (O → Eˣ)} {δ : Eˣ →* (O → Eˣ)}

theorem NegativeBlock.corner (D : NegativeBlock P h i R δ) (f : I → Eˣ → Eˣ)
    (hv : r.root i v = -1) : R.CornerValue i δ (-1) ((w.changed l f).1 h) := by
  refine P.negative f D.matrix D.single D.back D.scalar D.c D.ambient D.inner δ (-1) D.sign ?_ D.diagonal
  simp only [RootSigns.Coordinates.reorient]
  split <;> simp [hv]

variable [CharZero E]

/-- Pinning matrices, vector transport and root actions before the shift.
The scalar equation selecting the constant is proved separately. -/
structure PositiveBlock (P : w.ChamberWords l) (h : G) (i : I) (R : Adjacent U (O → Eˣ))
    (S : Adjacent V (O → Eˣ)) (d : Eˣ) where
  action : R.Action S X h
  slice : R.SliceAction S (r.reorient l) h i
  φ : (O → SL(3,E)) →* J
  matrix : R.Matrices j φ
  c : (O → Eˣ) × (O → Eˣ)
  point : S.roots v * action.twist c = c
  ambient : P.first h = φ (fun _ => FoldedLift.longest E)
  inner : g * P.second h * (h • g)⁻¹ = φ (fun j => FoldedLift.rescale ![c.1 j * c.2 j,c.2 j,1]
    (FoldedLift.pinned E (FoldedLift.reflection E)))
  constant : action.twist ((fun _ => d),(fun _ => d)) = ((fun _ => d),(fun _ => d))
  reflect : ∀ u, R.α (X.act₀ h u) = (R.β u)⁻¹
  folded : ∀ j t, R.α ((r.reorient l).coroot j t) = R.β ((r.reorient l).coroot j t)
  Z : Type*
  [act : MulAction J Z]
  vector : R.PinnedVector j Z
  transport : ∀ b, b * h = h * b → (s.reorient l).neg b i = false →
    Nonempty (Transport vector X b g (P.first b) (P.second b) c (fun _ => d))

attribute [instance] PositiveBlock.act

variable [IsAlgClosed E] {d : Eˣ} (f : I → Eˣ → Eˣ)
  (he : ∀ b j t, a b (f (s.back b j) t) = f j (a b t))
  (hl : ∀ i, f i (r.root i v) / f i (r.root i v)⁻¹ * (A i / B i) = r.root i v)
  (hr : ∀ y, X.regular y)
include hr

omit [CharZero E] in
theorem PointBlock.point (D : PointBlock P h i O) (hv : ∀ z : V, ∃ u, u ^ 2 = z) :
    ShiftedPointNorm r.common.full h (w.input f he hl (hr _)).fill := by
  obtain ⟨t,ht,hm⟩ := D.parameter
  have hy : D.block.Matches v (r.wordChange l (A / B) h * w.y h) := by
    refine ⟨t⁻¹,w.inj ?_,?_⟩
    · rw [P.ratio h,map_inv,map_inv,normalizerRatio]
      calc
        _ = P.first h * (j (D.block.coroot t) * P.first h)⁻¹ := by group
        _ = _ := by rw [← hm]; group
    · rw [map_inv,inv_div_inv]
      exact (mul_div_cancel_right (D.block.root v) (D.block.θ t)).symm.trans (congrArg (· / D.block.θ t) ht)
  obtain ⟨u,⟨Q⟩⟩ := D.block.adjusted_norm (r.reorient l) i D.single D.back D.scalar
    (tuple_power zero_lt_two) hv (unit_power zero_lt_two) D.diagonal v f
    (fun g => r.wordChange l (A / B) g * w.y g) hy
  apply (r.changeCoords l).shiftedPoint (w.input f he hl (hr _)).cycle (fun _ => ⟨hr _,trivial⟩)
    (r.changeShift l v f) u
  dsimp only [RootSigns.Coordinates.changeCoords]
  rw [w.change_fill l f he hl (hr _)]
  exact Q

include he hl in
theorem PositiveBlock.support (D : PositiveBlock P h i R S d) (z : Eˣ)
    (hf : (r.reorient l).coroot i (f i 1) = R.highest (fun _ => z))
    (hsq : d ^ 2 = z * FoldedLift.twoUnit E) :
    ∃ u : U, Supported R S i (r.reorient l).common.full h
      (w.changed l f * (r.reorient l).common.full.boundary (u,1)) := by
  refine P.positive f D.matrix D.action D.slice (tuple_power (by decide)) (unit_power zero_lt_two)
    D.c D.point D.ambient D.inner _ _ hf D.constant ?_ D.reflect D.folded he hl (hr _)
    ⟨hr _,trivial⟩ (fun _ => ⟨hr _,trivial⟩) D.vector D.transport
  funext j
  rw [Pi.pow_apply,Pi.mul_apply]
  exact hsq

end Langlands.Endoscopy.Weighted.WeylCup.SignedAction.Words
