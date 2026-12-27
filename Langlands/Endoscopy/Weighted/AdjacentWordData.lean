import Langlands.Endoscopy.Weighted.SignedCornerEvaluation

/-! # Adjacent blocks of transported normalizer words -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal Matrix
open scoped MatrixGroups

namespace Adjacent
variable {G U V J P Z : Type*} [Group G] [CommGroup U] [CommGroup V] [CommGroup P]
  [Group J] [MulDistribMulAction G J] [MulAction J Z] {j : U →* J}
  {R : Adjacent U P} {X : TorusComplex G U V} {g : J}

/-- On a tuple of simple-root vectors the ambient word transports the
coefficients and the inner word preserves the chosen pinning. -/
structure Transport (w : R.PinnedVector j Z) (X : TorusComplex G U V) (a : G) (g n m : J)
    (c : P × P) (d : P) where
  ρ : MulAut (P × P)
  roots : ∀ u, R.roots (X.act₀ a u) = ρ (R.roots u)
  constant : ρ (d,d) = (d,d)
  weights : ∀ u, j u • w.family c = w.family (R.roots u * c)
  source : Z
  first : n • source = w.family (ρ c)
  second : (g * m * (a • g)⁻¹) • source = w.family c

variable {w : R.PinnedVector j Z} {a : G} {n m : J} {c : P × P} {d : P}
  (T : Transport w X a g n m c d)

include T in
theorem Transport.fixes {y : U} (hy : j y = normalizerRatio a n m g)
    {u : U} (hu : R.roots u * c = (d,d)) : j (y * (u⁻¹ * X.act₀ a u)) • w.family 1 = w.family 1 := by
  have he : R.roots y * c = T.ρ c := by
    apply w.inj
    rw [← T.weights,hy,normalizerRatio]
    have hg : n * a • g * m⁻¹ * g⁻¹ = n * (g * m * (a • g)⁻¹)⁻¹ := by group
    rw [hg,mul_smul,← T.second,inv_smul_smul,T.first]
  have ht : R.roots (y * (u⁻¹ * X.act₀ a u)) = 1 := by
    have e := congrArg T.ρ hu
    rw [map_mul,T.constant,← he,← hu] at e
    have eq : T.ρ (R.roots u) * R.roots y = R.roots u := by
      rw [← mul_assoc] at e
      exact mul_right_cancel e
    rw [map_mul,map_mul,map_inv,T.roots,mul_comm (R.roots y),mul_assoc,eq,inv_mul_cancel]
  exact w.fixes ⟨congrArg Prod.fst ht,congrArg Prod.snd ht⟩

end Adjacent

namespace SignedAction.Words
open Adjacent
variable {G Γ : Type} [Group G] [Group Γ] {I U V J K : Type*} [CommGroup K]
  [CommGroup U] [CommGroup V] [Fintype I] [Group J] [MulDistribMulAction G J]
  {X : TorusComplex G U V} {a : G →* MulAut K} {s : RootSigns G I}
  {L : SignedAction Γ s} {r : s.Coordinates a X} {j : U →* J} {n m : G → J}
  {g : J} {v : V} {A B : I → K} (w : L.Words r j n m g v A B) (l : I → Bool)

/-- The two normalizer words in a chamber and their ratio in the
original cochain torus. -/
structure ChamberWords where
  first : G → J
  second : G → J
  ratio : ∀ h, j (r.wordChange l (A / B) h * w.y h) = normalizerRatio h (first h) (second h) g

def chamberWords (p : s.Restriction n) (q : s.Restriction m)
    (hp : p.Labels j (fun i => r.coroot i (A i)))
    (hq : q.Labels ((MulAut.conj g⁻¹).toMonoidHom.comp j) (fun i => r.coroot i (B i)))
    {u : p.H} {u' : q.H} (hu : p.Chamber l u) (hu' : q.Chamber l u') : w.ChamberWords l where
  first := p.inChamber u
  second := q.inChamber u'
  ratio := w.ratio_change l p q hp hq hu hu'

variable {w l} (P : w.ChamberWords l) {h : G} {i : I} {E O : Type*} [Field E]
  {φ : (O → SL(3,E)) →* J} {R : Adjacent U (O → Eˣ)} {S : Adjacent V (O → Eˣ)}
  (f : I → K → K)

abbrev changed (w : L.Words r j n m g v A B) (l : I → Bool) (f : I → K → K) :=
  (r.reorient l).correctedFill v f (fun h => r.wordChange l (A / B) h * w.y h)

/-- In the negative case the reflection value is supported in the
adjacent coroot torus and at the single auxiliary coordinate. -/
theorem ChamberWords.negative (D : R.Matrices j φ)
    (hs : ∀ b, (s.reorient l).neg h b = true ↔ b = i) (hb : s.back h i = i)
    (ha : ∀ u, a h u = u) (c : O → Eˣ)
    (hn : P.first h = φ (fun _ => FoldedLift.longest E))
    (hm : g * P.second h * (h • g)⁻¹ = φ (fun j => FoldedLift.corner
      (FoldedLift.rescale ![c j,1] (FoldedLift.reflection E))))
    (δ : K →* (O → Eˣ)) (k : K) (hk : δ k = fun _ => -1)
    (hv : (r.reorient l).root i v = k)
    (hd : ∀ u, (r.reorient l).coroot i u = R.highest (δ u)) :
    R.CornerValue i δ k ((w.changed l f).1 h) := by
  refine corrected_corner R δ k v f _ hs hb ha hv hd ⟨c⁻¹,?_⟩
  rw [hk]
  exact D.negative w.inj (P.ratio h) hn c hm

variable {Z : Type*} [MulAction J Z] [CharZero E]

/-- The symmetric-square formula supplies the word ratio. The same
boundary shift equalizes both coefficients and gives positive support. -/
theorem ChamberWords.positive (D : R.Matrices j φ) (C : R.Action S X h)
    (D₀ : R.SliceAction S (r.reorient l) h i)
    (hc : ∀ t : O → Eˣ, ∃ u, u ^ 3 = t) (hs : ∀ t : K, ∃ u, u ^ 2 = t)
    (c : (O → Eˣ) × (O → Eˣ)) (hv : S.roots v * C.twist c = c)
    (hn : P.first h = φ (fun _ => FoldedLift.longest E))
    (hm : g * P.second h * (h • g)⁻¹ = φ (fun j => FoldedLift.rescale ![c.1 j * c.2 j,c.2 j,1]
      (FoldedLift.pinned E (FoldedLift.reflection E))))
    (z d : O → Eˣ) (hf : (r.reorient l).coroot i (f i 1) = R.highest z)
    (hd : C.twist (d,d) = (d,d)) (hsq : d ^ 2 = z * (fun _ => FoldedLift.twoUnit E))
    (hα : ∀ u, R.α (X.act₀ h u) = (R.β u)⁻¹)
    (hfold : ∀ j t, R.α ((r.reorient l).coroot j t) = R.β ((r.reorient l).coroot j t))
    (he : ∀ b j t, a b (f (s.back b j) t) = f j (a b t))
    (hl : ∀ i, f i (r.root i v) / f i (r.root i v)⁻¹ * (A i / B i) = r.root i v)
    (hr : X.regular (w.corrected f)) (hr' : (r.reorient l).common.full.regular (w.changed l f).1)
    (hu : ∀ u, (r.reorient l).common.full.regular
      (w.changed l f * (r.reorient l).common.full.boundary (u,1)).1)
    (W : R.PinnedVector j Z)
    (ht : ∀ b, b * h = h * b → (s.reorient l).neg b i = false →
      Nonempty (Transport W X b g (P.first b) (P.second b) c d)) :
    ∃ u : U, Supported R S i (r.reorient l).common.full h
      (w.changed l f * (r.reorient l).common.full.boundary (u,1)) := by
  have hx := (w.chamber l f he hl hr).cycle (w.input f he hl hr).cycle hr'
  refine C.supported (r.reorient l) i v f _ D₀.single D₀.back D₀.scalar hc hs D₀.kills c hv
    _ z d (D.positive w.inj (P.ratio h) hn c hm) hf hd hsq hα hfold ?_ hx hu W ?_
  · intro j t
    have h₁ := he h j t
    rw [D₀.scalar,D₀.scalar] at h₁
    exact h₁
  · intro u h₁ b hb h₂
    obtain ⟨T⟩ := ht b hb h₂
    exact T.fixes (P.ratio b) h₁

end SignedAction.Words
end Langlands.Endoscopy.Weighted.WeylCup
