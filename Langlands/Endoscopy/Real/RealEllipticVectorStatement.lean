import Langlands.Endoscopy.Real.RealEllipticKernelStatement
import Langlands.GroupScheme.Rational.TorusNormalizer

/-! # The twisted splitting invariant in the type D vector representation -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin EllipticWord EllipticKostant EllipticFiltration
  EllipticPosition EllipticSplitting EllipticToral EllipticPinning EllipticKernel
  EllipticBigCell

/-- An isotropic column that is an eigenvector for the diagram permutation is fixed. -/
def RealEllipticVectorStatement : Prop :=
  ∀ (m : ℕ) (Q : Mat m), EllipticFiltration.Isometry Q → ∀ (j : Index m) (z : ℂ),
    (∀ i, Q (EllipticKernel.flip m i) j = Q i j * z) → z = 1

namespace EllipticVector

universe u v

variable {m n : ℕ} [NeZero m] {G : Type u} {L : Type v} [Group G] [MulAction G L]
  {ρ : G →* Mat m} {ι : Point (X m) →* G} {φ : Wall m → SL →* G}
  {U V D : Subgroup G} {matrix : L → Mat m} {S A : MulAut G} {τ F : L → L}
  {Y Z : L} {k : Fin m → ℝ} {c : Upper m → ℂˣ}

/-- The real and diagram actions in the vector representation. -/
structure Actions (ρ : G →* Mat m) (matrix : L → Mat m) (U V : Subgroup G)
    (S A : MulAut G) (τ F : L → L) : Prop where
  real (g i j) : ρ (S g) i j = star (ρ g (realIndex m i) (realIndex m j))
  diagram (g i j) : ρ (A g) i j = ρ g (EllipticKernel.flip m i) (EllipticKernel.flip m j)
  realLie (x i j) : matrix (τ x) i j = star (matrix x (realIndex m i) (realIndex m j))
  diagramLie (x i j) : matrix (F x) i j = matrix x (EllipticKernel.flip m i) (EllipticKernel.flip m j)
  realU (u) : u ∈ U → S u ∈ U
  realV (v) : v ∈ V → S v ∈ V
  diagramU (u) : u ∈ U → A u ∈ U
  diagramV (v) : v ∈ V → A v ∈ V
  commute : Function.Commute A S

omit [NeZero m] in
theorem permute_mul (π : Equiv.Perm (Index m)) (B C : Mat m) (i j : Index m) :
    (B * C) (π i) (π j) = ∑ l, B (π i) (π l) * C (π l) (π j) := by
  rw [Matrix.mul_apply]
  exact (Equiv.sum_comp π (fun l => B (π i) l * C l (π j))).symm

omit [NeZero m] in
theorem Actions.real_smul (a : Actions ρ matrix U V S A τ F) (r : Realization ρ U V matrix)
    (g : G) (x : L) : τ (g • x) = S g • τ x := by
  apply r.faithful
  ext i j
  rw [a.realLie, r.equivariant, r.equivariant, ← map_inv S]
  simp only [permute_mul (realIndex m), Matrix.mul_apply, star_sum, star_mul, a.real, a.realLie,
    mul_comm]

omit [NeZero m] in
theorem Actions.diagram_smul (a : Actions ρ matrix U V S A τ F) (r : Realization ρ U V matrix)
    (g : G) (x : L) : F (g • x) = A g • F x := by
  apply r.faithful
  ext i j
  rw [a.diagramLie, r.equivariant, r.equivariant, ← map_inv A]
  simp only [permute_mul (EllipticKernel.flip m), Matrix.mul_apply, a.diagram, a.diagramLie]

omit [NeZero m] in
theorem Actions.fixed (a : Actions ρ matrix U V S A τ F) (r : Realization ρ U V matrix)
    (hy : matrix Y = Matrix.diagonal (EllipticAxes.frequency k)) : F Y = Y := by
  have hp (i : Index m) : EllipticAxes.frequency k (EllipticKernel.flip m i) = EllipticAxes.frequency k i := by
    rcases i with (_ | i) | (_ | i) <;> simp [EllipticKernel.flip, Equiv.swap_apply_def, EllipticAxes.frequency, extend]
  apply r.faithful
  ext i j
  rw [a.diagramLie, hy, Matrix.diagonal_apply, Matrix.diagonal_apply, hp]
  simp

theorem fixed_diagonalizer (hf : RealEllipticVectorStatement) (hk : RealEllipticKernelStatement.{0})
    (a : Actions ρ matrix U V S A τ F) (r : Realization ρ U V matrix) (t : VectorTorus ρ ι)
    (hy : matrix Y = Matrix.diagonal (EllipticAxes.frequency k))
    (hr : ∀ g : G, g • Y = Y → g ∈ ι.range) (h : G) (hh : F (h • Y) = h • Y) :
    ∃ g : G, A g = g ∧ g • Y = h • Y ∧ ∀ x, g * ι x * g⁻¹ = h * ι x * h⁻¹ := by
  rw [a.diagram_smul r, a.fixed r hy] at hh
  obtain ⟨w,hw⟩ := hr (h⁻¹ * A h) (by rw [mul_smul, hh, inv_smul_smul])
  have hw' : A h = h * ι w := by rw [hw, mul_inv_cancel_left]
  have hp (j : Fin m) : w (Multiplicative.ofAdd (axis (some j))) = 1 := by
    apply Units.ext
    apply hf m (ρ h) (t.isometry h) (.inl (some j))
    intro i
    have he := a.diagram h i (.inl (some j))
    rw [hw', map_mul, t.weights, Matrix.mul_diagonal,
      show EllipticKernel.flip m (.inl (some j)) = .inl (some j) by simp [EllipticKernel.flip, Equiv.swap_apply_def]] at he
    exact he.symm
  obtain ⟨d,hd⟩ := (hk m ℂˣ w).mpr hp
  refine ⟨h * ι d,?_,?_,fun x => EllipticDescent.conjugate_mul h d x⟩
  · rw [map_mul, hw', diagram_action t a.diagram, mul_assoc, ← map_mul ι, hd]
  rw [mul_smul, r.diagonal_fixes hy (t.weights d)]

/-- Data at the initial toral element and the real section element. -/
structure SectionData (matrix : L → Mat m) (τ F : L → L) (Y Z : L)
    (k : Fin m → ℝ) (c : Upper m → ℂˣ) : Prop where
  decreasing : StrictAnti k
  positive (i) : 0 < k i
  initial : matrix Y = Matrix.diagonal (EllipticAxes.frequency k)
  real : τ Z = Z
  fixed : F Z = Z
  bounded : AtLeast grade (-1) (matrix Z)
  simple (a : Upper m) : EllipticWord.height m (coroot a) = 1 →
    matrix Z (row a) (col a) = ((c a)⁻¹).val
  invariant (a : Upper m) : EllipticWord.height m (coroot a) = 1 → c (swapLast m a) = c a
  scale (a : Upper m) : EllipticWord.height m (coroot a) = 1 →
    ∃ r : ℝ, 0 < r ∧ (c a : ℂ) = r

/-- The vector representation with pinned rank one subgroups. -/
structure Data (ρ : G →* Mat m) (ι : Point (X m) →* G) (φ : Wall m → SL →* G)
    (U V : Subgroup G) (matrix : L → Mat m) : Prop where
  lie : Realization ρ U V matrix
  torus : VectorTorus ρ ι
  pinning : Pinning ρ ι φ U V
  injective : Function.Injective ι
  positive (u) : u ∈ U → ρ u = 1 → u = 1
  negative (v) : v ∈ V → ρ v = 1 → v = 1

/-- Splitting for the specified embedding and word, allowing a choice of representative. -/
def Trivial (ι : Point (X m) →* G) (φ : Wall m → SL →* G) (S A : MulAut G)
    (Y : L) (h : G) (b : Word m n) : Prop :=
  ∃ g : G, A g = g ∧ g • Y = h • Y ∧ (∀ x, g * ι x * g⁻¹ = h * ι x * h⁻¹) ∧
    ∃ u : cycles (diagram m), transported ι S g (representative (φ ∘ b) (Fin.last n))
      (correction exponent (fun _ => phase)) = ι u.val ∧ classOf (diagram m) u = 1

/-- Each auxiliary assertion is independent of the given pinning and Lie elements. -/
structure Lemmas : Prop where
  kostant : RealEllipticKostantStatement.{u,v,0}
  spin : RealEllipticSpinStatement.{0}
  word : RealEllipticWordStatement
  axes : RealEllipticAxesStatement
  position : RealEllipticPositionStatement
  toral : RealEllipticToralStatement
  filtration : RealEllipticFiltrationStatement
  pinning : RealEllipticPinningStatement
  kernel : RealEllipticKernelStatement.{0}
  descent : RealEllipticDescentStatement
  vector : RealEllipticVectorStatement

theorem twisted (l : Lemmas.{u,v}) (d : Data ρ ι φ U V matrix)
    (a : Actions ρ matrix U V S A τ F) (s : SectionData matrix τ F Y Z k c)
    (hd : D ≤ Subgroup.normalizer ι.range) (cover : OppositeCover U D V)
    (q h : G) (hq : S q = q) (hh : h • Y = q • Z) (hf : F (q • Z) = q • Z)
    (b : Word m n) (e : Fin n ≃ Upper m)
    (he : ∀ i, act b i.castSucc (coroot (b i).val) = coroot (e i))
    (hl : remaining (act b (Fin.last n)) = ∅) : Trivial ι φ S A Y h b := by
  have hr := rational d.lie d.torus l.spin l.toral l.word l.axes d.positive d.negative
    a.realU a.realV (a.real_smul d.lie) s.real a.realLie s.decreasing s.positive
    (path_matrix d.lie d.torus d.pinning s.initial b) hl
  have hreg : ∀ g : G, g • Y = Y → g ∈ ι.range := by simpa using hr.regular
  obtain ⟨g,hg,hg',hemb⟩ := fixed_diagonalizer l.vector l.kernel a d.lie d.torus s.initial
    hreg h (by rw [hh, hf])
  have hnon (i : Upper m) (hi : EllipticWord.height m (coroot i) = 1) :
      matrix Z (row i) (col i) ≠ 0 := by rw [s.simple i hi]; exact Units.ne_zero _
  obtain ⟨x,hx,hx',_⟩ := d.lie.normalize d.torus l.spin l.position hd cover s.initial s.bounded
    hnon (g := q⁻¹ * h) (by rw [mul_smul, hh, inv_smul_smul])
  have co := (model l.word l.pinning d.lie d.torus d.pinning s.decreasing s.positive c s.initial
    s.bounded s.simple b e he).coordinates l.word l.filtration
  refine ⟨g,hg,hg',hemb,?_⟩
  exact EllipticDescent.twisted l.kostant l.word l.axes l.descent d.pinning.toOnTorus b e he hl
    s.decreasing s.positive c s.invariant s.scale co hr ⟨x,hx,by simpa using hx'⟩ q g hq
    (by rw [path_zero, hg', hh]) (quasi_action d.torus a.real) d.injective
    (diagram_action d.torus a.diagram) a.commute hg F (a.diagram_smul d.lie) a.diagramU
    a.diagramV (by rw [path_zero, a.fixed d.lie s.initial]) s.fixed

/-- Any character on the twisted cohomology group evaluates to one at this cocycle. -/
theorem Trivial.factor {h : G} {b : Word m n} (ht : Trivial ι φ S A Y h b)
    (χ : H1 (diagram m) →* ℂˣ) :
    ∃ g : G, A g = g ∧ g • Y = h • Y ∧ (∀ x, g * ι x * g⁻¹ = h * ι x * h⁻¹) ∧
      ∃ u : cycles (diagram m), transported ι S g (representative (φ ∘ b) (Fin.last n))
        (correction exponent (fun _ => phase)) = ι u.val ∧ χ (classOf (diagram m) u) = 1 := by
  obtain ⟨g,hg,hy,he,u,hu,ht'⟩ := ht
  exact ⟨g,hg,hy,he,u,hu,by rw [ht',map_one]⟩

section Borel

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped _root_.CategoryTheory.MonObj

variable {H B : GroupScheme (Spec (CommRingCat.of ℂ))}
  {T : CommGroupScheme (Spec (CommRingCat.of ℂ))} {i : T.toGrp ⟶ H} {j : B ⟶ H}
  {chart : Point (X m) →* Points H}

omit [NeZero m] in
theorem normalizer (ht : ∀ g, g ∈ chart.range ↔ ∃ x : Points T.toGrp, x ≫ i.hom.hom = g) :
    normalizerPoints i ≤ Subgroup.normalizer chart.range := by
  have aux {g : Points H} (hg : g ∈ normalizerPoints i) {x : Points H} (hx : x ∈ chart.range) :
      g * x * g⁻¹ ∈ chart.range := by
    obtain ⟨σ,hσ⟩ := (mem_normalizerPoints i).mp hg
    obtain ⟨y,rfl⟩ := (ht x).mp hx
    refine (ht _).mpr ⟨y ≫ (CommGroupScheme.groupHom σ.hom).hom.hom, ?_⟩
    simpa only [constantPoint_self] using (hσ.conj_comp _ y).symm
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨aux hg,fun h => ?_⟩
  simpa [mul_assoc] using aux ((normalizerPoints i).inv_mem hg) h

variable [MulAction (Points H) L] {R : Points H →* Mat m} {P : Wall m → SL →* Points H}
  {W W' : Subgroup (Points H)} {σ θ : MulAut (Points H)}

/-- A longest word and trivial splitting class over a connected reductive Borel pair. -/
theorem borel (lc : RealEllipticBigCellStatement.{0}) (l : Lemmas.{0,v})
    (hH : IsConnectedReductive H) (hb : IsBorelPair j i) (hd : Radicals j i W W')
    (ht : ∀ g, g ∈ chart.range ↔ ∃ x : Points T.toGrp, x ≫ i.hom.hom = g)
    (d : Data R chart P W W' matrix) (a : Actions R matrix W W' σ θ τ F)
    (s : SectionData matrix τ F Y Z k c)
    (q h : Points H) (hq : σ q = q) (hh : h • Y = q • Z) (hf : F (q • Z) = q • Z) :
    ∃ (b : Word m (count m)) (e : Fin (count m) ≃ Upper m),
      (∀ t, act b t.castSucc (coroot (b t).val) = coroot (e t)) ∧
      remaining (act b (Fin.last _)) = ∅ ∧ Trivial chart P σ θ Y h b := by
  obtain ⟨b,e,he,hl⟩ := longest l.word m
  exact ⟨b,e,he,hl,twisted l d a s (normalizer ht) (lc j i hH hb W W' hd) q h hq hh hf b e he hl⟩

end Borel

end EllipticVector

end Langlands.Endoscopy.Real
