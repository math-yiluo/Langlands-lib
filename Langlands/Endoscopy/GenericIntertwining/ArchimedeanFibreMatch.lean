import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFibreRay
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAngularRay

/-! # Matching the affine positions of every oriented complex wall -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.PinnedPath

open Langlands.RealReductive Langlands.Weil.Archimedean
open ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.Wall SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open RelativeGrading
open scoped _root_.Matrix Classical NNReal Pointwise

section General

variable {n : ℕ} {κ : Kind} {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {P Q U S T V : ParabolicPair R} {A : ParabolicPair P.zeroLevi}
  {L M N C C' C'' : Levi κ n} {p q p' q' : Signed n} {F F₁ : Frame κ n E G}
  {a : WeylLift P Q} {b : WeylLift Q U} {w : WeylLift P U}
  {a₁ : WeylLift S T} {b₁ : WeylLift T V} {w₁ : WeylLift S V}
  (Z : PinnedPath C C' C'' p q F a b w) (J : Paths C C' C'' p q)
  (Z₁ : PinnedPath L M N p' q' F₁ a₁ b₁ w₁) (H : Paths L M N p' q')
  (h : L.splitCenter = ⊤) (ht : Twist.split.Fits L)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ)) (hφ : φ.Bounded)
  (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m) {X Y : P.splitPart}
  (f : WeylLift ((P.lexChamber X).refinement A) S) (hf : f.rep = 1)
  {δ : Module.Dual ℝ P.splitPart} (x : A.ComplexDual)

local notation "D" => Z.grading J complexDegree
local notation "D₁" => Z₁.grading H complexDegree
local notation "Ξ" => Z₁.angularAt H ht φ hφ u m hm f
local notation "i₀" => chamber X
local notation "j₀" => chamber Y
local notation "W" => WeylLift.ratio (chamberLift P X) (chamberLift P Y)

/-- Compatibility of a fine parameter with the inner exponent after removing
its outer exponent. It is tested directly on signed cocharacters. -/
def InnerRadial : Prop :=
  ∀ α ∈ positive κ n ∪ -positive κ n, ∀ (B : A.splitPart) (V : P.splitPart),
    splitMatrix κ K α = B.val + V.val → ∀ t : ℝ,
      φ.rootValue α (radialUnit t) = Complex.exp ((t : ℂ) * x B)

variable (hr : InnerRadial φ x)

include hf hr in
set_option maxHeartbeats 800000 in
private theorem affine_line (B : Weight n → WallBlock) {α : Lattice n}
    (hα : α ∈ (D).signedLines C δ) :
    ∃ p : Position, p.ReadsComplex ((D).degree (restrict C α)) (φ.rootCharacter ht h α) ∧
      ∃ d : ℕ+, p.OnCoroot x (((D).spectrum B).axisAt (i₀) δ) complexDegree
        ((complexDegree.val * d.val) • (Ξ).axis (Z₁.root.rayAt f α)) ∧
        ∀ a s : ℂ, Position.Expansion a s ((Ξ).blocks (Z₁.root.rayAt f α))
          [⟨p.type, d.val * a, d.val * s⟩] := by
  obtain ⟨ha, hβ⟩ := Finset.mem_filter.mp hα
  obtain ⟨hs, he⟩ := Finset.mem_filter.mp hβ
  have hmat := Z₁.root.matrices.along hf
  let g : SplitMatrices L (P.refinement A) := hmat
  have hal : α ∈ L.splitCenter := by rw [h]; trivial
  obtain ⟨B', hb⟩ := Z.projected_coroot J complexDegree B g hal hs
  rw [he] at hb
  have hv := hr α ha B' ((complexDegree.val * (((D).degree (restrict C α)).val : ℝ)) •
      ((D).spectrum B).axis δ) (by
    rw [← g.coe_eval hal, hb, P.coe_refinementSplitEquiv])
  obtain ⟨χ, hχ, hspec, hvalue⟩ := Z₁.angularAt_line H h ht φ hφ u m hm f ha
  let p : Position := ⟨.inr χ.weight.natAbs, ((D).degree (restrict C α)).val, x B' / 2⟩
  have hx : x B' = 2 * p.offset := by change x B' = 2 * (x B' / 2); ring
  refine ⟨p, ⟨rfl, fun t => (hv t).trans (by rw [hx]), χ.weight, rfl, ?_⟩,
    (D₁).degree (restrict L α), ?_, ?_⟩
  · intro z hz
    change φ.rootValue α z = _
    rw [← hvalue z hz]
    simp [χ.character_eq, hz]
  · refine ⟨((D).degree (restrict C α)).val, B', by positivity, ?_, ?_, ?_⟩
    · simp [p]
    · simpa [complexDegree] using hx
    · have ht' := Z₁.coroot_at hf H h complexDegree (complexBlocks H.P Z₁.hL
        (le_of_eq H.weights.first) ht φ.angularComplex (φ.angularComplex_bounded hφ) u m hm) ha
      exact ht'.trans hb
  · intro a s
    rw [hspec]
    exact Position.angular_expansion _ χ hχ a s (k := χ.weight) (fun z hz => by
      simp [χ.character_eq, hz])

variable (htC : Twist.split.Fits C)
  (ψ : ClassicalAdjoint.Parameter C .split (1 : ComplexWeil →ₜ* ℂˣ)) (hψ : ψ.Bounded)

local notation "ℬ" => complexBlocks J.P Z.hL (le_of_eq J.weights.first) htC ψ hψ u m hm
local notation "𝒟" => RelativeGrading.spectrum D ℬ

include h hf hr in
set_option maxHeartbeats 1800000 in
theorem matches_at (hd : RootModel.EvenEntries L R) (hdiag : ψ.RefinesDiagonal φ)
    (hδ : δ ∈ (labeling P).pos (i₀))
    (hc : (labeling P).pos (j₀) = RootArrangement.cross ((labeling P).pos (i₀)) δ) :
    (Ξ).MatchesPositions (W) x ((𝒟).axisAt (i₀) δ) ((𝒟).standard.blocks δ) := by
  let Γ := (W).refinedDirections A
  let ι := Z.fibreLine J complexDegree Z₁.root f δ
  obtain ⟨hi, he⟩ := Z.fibreLine_spec Z₁.root Z₁.hL h (a := (i₀).lift) (b := (j₀).lift)
    (A := A) rfl hf J complexDegree Z₁.shape hd hδ hc
  have aux (γ) (hγ : γ ∈ Γ) :=
    Z.affine_line J Z₁ H h ht φ hφ u m hm f hf x hr (ℬ) (α := ι γ) (δ := δ) (hi.1 hγ)
  let _ : Nonempty Position := ⟨⟨.inr 0, 0, 0⟩⟩
  choose! p hp hpos using aux
  refine RootSpectrum.matches_of_coroots complexDegree p ?_ ?_
  · intro γ hγ
    have hv := hpos γ hγ
    rw [show Z₁.root.rayAt f (ι γ) = γ from he γ hγ] at hv
    exact hv
  · exact (D).complex_expansion_signed J.weights.first Z.hL htC ψ hψ φ hdiag ht h
      (Z.degree_neg J complexDegree) (((labeling P).chamber (i₀)).subset hδ) u m hm Γ ι hi p hp

end General

open ComplexClassical
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)

variable {n : ℕ} {κ : Kind} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) ℂ)]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) ℂ) G}
  {P Q U S T V : ParabolicPair R} {A : ParabolicPair P.zeroLevi}
  {L M N C C' C'' : Levi κ n} {p q p' q' : Signed n} {F F₁ : Frame κ n ℂ G}
  {a : WeylLift P Q} {b : WeylLift Q U} {w : WeylLift P U}
  {a₁ : WeylLift S T} {b₁ : WeylLift T V} {w₁ : WeylLift S V}
  (Z : PinnedPath C C' C'' p q F a b w) (J : Paths C C' C'' p q)
  (Z₁ : PinnedPath L M N p' q' F₁ a₁ b₁ w₁) (H : Paths L M N p' q')
  (h : L.splitCenter = ⊤) (ht : Twist.split.Fits L) (htC : Twist.split.Fits C)
  (d : Fin n → ComplexCharacterData) (hu : IsUnitary (dataCharacter d))
  (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m) {X Y : P.splitPart}
  (f : WeylLift ((P.lexChamber X).refinement A) S)
  {δ : Module.Dual ℝ P.splitPart}

local notation "φ" => torusAdjoint L (dataCharacter d)
local notation "ψ" => torusAdjoint C (dataCharacter d)
local notation "𝒟" => RelativeGrading.spectrum (Z.grading J complexDegree)
  (complexBlocks J.P Z.hL (le_of_eq J.weights.first) htC (ψ) (torusAdjoint_bounded C hu) u m hm)
local notation "Ξ" => Z₁.angularAt H ht (φ) (torusAdjoint_bounded L hu) u m hm f

include Z₁ ht h in
theorem innerRadial_torus (ho : torusExponent P d = 0) :
    InnerRadial (φ) (torusExponent A d) := by
  intro α _ B V he t
  rw [Z₁.complexRadial_eval _ _ h (Z₁.complexRadial_torus ht h d)]
  have hv : torusExponent S d (Z₁.root.matrices.eval α) =
      torusExponent A d B + torusExponent P d V := by
    simp only [torusExponent_apply, Z₁.root.matrices.coe_eval (show α ∈ L.splitCenter by
      rw [h]; trivial), he, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hv, ho, show (0 : P.ComplexDual) V = 0 from rfl, add_zero]

include h in
set_option maxHeartbeats 1200000 in
/-- When the outer exponent is zero the principal character data themselves
give the required inner exponent and diagonal refinement at every wall. -/
theorem matches_torus_at (hf : f.rep = 1) (hd : RootModel.EvenEntries L R)
    (ho : torusExponent P d = 0) (hδ : δ ∈ (labeling P).pos (chamber X))
    (hc : (labeling P).pos (chamber Y) = RootArrangement.cross ((labeling P).pos (chamber X)) δ) :
    (Ξ).MatchesPositions ((chamber X).lift.ratio (chamber Y).lift) (torusExponent A d)
      ((𝒟).axisAt (chamber X) δ) ((𝒟).standard.blocks δ) :=
  Z.matches_at J Z₁ H h ht (φ) (torusAdjoint_bounded L hu) u m hm f hf (torusExponent A d)
    (Z₁.innerRadial_torus h ht d ho) htC (ψ) (torusAdjoint_bounded C hu) hd
    (Parameter.refinesDiagonal_of_conjugate _ _ ht h (torusAdjoint_conjugate C L _)) hδ hc

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.PinnedPath
