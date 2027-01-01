import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPrincipalGraph
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitFrame
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCentralDiagonal
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAdjointSigns
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.InductionInStagesSections

/-! # Central signs under refinement of parabolics -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive ClassicalTits ClassicalWeight CentralBlocks LiftScalar
open SmoothModel
open scoped _root_.Matrix Classical

universe v b d

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Graph

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {R : RealReductiveGroup 𝔸 G}
  {π : HilbertRepresentation.{v,b} G} {ρ : HilbertRepresentation.{v,d} G}

theorem SmoothModel.PrincipalGraph.scalar (J : PrincipalGraph R π ρ) {g : G} {s : ℂ}
    (h : ∀ y : ρ.Space, ρ.action g y = s • y) (x : π.Space) : π.action g x = s • x := by
  refine closure_minimal ?_ (isClosed_eq (π.action g).continuous
    (continuous_const_smul s)) (dense_harishChandraSpace R π.toFrechet x)
  intro u hu
  obtain ⟨y, hy⟩ := J.dom u hu.1
  have he := J.space.sub_mem (J.stable g u y hy) (J.space.smul_mem s hy)
  change (π.action g u - s • u, ρ.action g y - s • y) ∈ J.space at he
  rw [h, sub_self] at he
  exact sub_eq_zero.mp (J.left _ he)

variable {P : ParabolicPair R} {τ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

theorem SmoothModel.PrincipalGraph.induced_scalar {ν : P.ComplexDual}
    (J : PrincipalGraph R π (P.normalizedInduction τ ν)) {m : P.zeroLeviSubgroup}
    (hc : ∀ g : G, Commute (m : G) g) {s : ℂ} (hs : ∀ y : τ.Space, τ.action m y = s • y)
    (x : π.Space) : π.action (m : G) x = s • x := by
  apply J.scalar _ x
  intro y
  refine (P.denseRange_normalizedInductionEmbed τ ν).induction_on y
    (isClosed_eq ((P.normalizedInduction τ ν).action (m : G)).continuous
      (continuous_const_smul (T := (P.normalizedInduction τ ν).Space) s)) ?_
  intro F
  rw [P.normalizedInduction_action_embed]
  refine Eq.trans ?_ (map_smul (P.normalizedInductionEmbed τ ν) s F)
  apply congrArg (P.normalizedInductionEmbed τ ν)
  apply Subtype.ext
  funext g
  change F.val ((m : G)⁻¹ * g) = s • F.val g
  rw [(hc g).inv_left.eq]
  have he := ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property g
    (m⁻¹ : P.zeroLeviSubgroup) (m⁻¹ : P.zeroLeviSubgroup).property
  change F.val (g * (m : G)⁻¹) = τ.action (m⁻¹)⁻¹ (F.val g) at he
  rw [he, inv_inv, hs]

end Graph

namespace ArchimedeanClassical

variable {κ : Kind} {n : ℕ} {K E D : Type*} [RCLike K] [RCLike E] [RCLike D]
  {C L : Levi κ n} {F : Frame κ n E G} {F₁ : Frame κ n D G}
  {χ : Lattice n →+ Additive ℂˣ} {H : Subgroup G} {ρ : HilbertRepresentation.{v,d} H}

/-- A scalar action at minus one on all integral cocharacters of a split center. -/
def LatticeAction (F : Frame κ n E G) (ρ : HilbertRepresentation.{v,d} H)
    (L : Levi κ n) (χ : Lattice n →+ Additive ℂˣ) : Prop :=
  ∀ x ∈ L.splitCenter, ∃ m : H, F.read m = torus κ E x (-1) ∧
    ∀ y : ρ.Space, ρ.action m y = ((χ x).toMul : ℂ) • y

omit [IsTopologicalGroup G] in
theorem BlockAction.lattice {s : Fin n → ℂ} (h : BlockAction F ρ L s) (hf : F.Faithful)
    (hs : ∀ i, coord L i ≠ 0 → ((χ (block L i)).toMul : ℂ) = s i) :
    LatticeAction F ρ L χ := fun x hx => h.split hf hs ⟨x, hx⟩

omit [IsTopologicalGroup G] in
theorem LatticeAction.blocks (h : LatticeAction F ρ L χ) {s : Fin n → ℂ}
    (hs : ∀ i, coord L i ≠ 0 → ((χ (block L i)).toMul : ℂ) = s i) : BlockAction F ρ L s := by
  intro i hi
  obtain ⟨m, hm, hm'⟩ := h (block L i) (block_mem L i)
  exact ⟨m, hm, fun y => by rw [hm', hs i hi]⟩

private theorem commute_sign {x : Lattice n} {X : Matrix (Coord κ n) (Coord κ n) K}
    (h : Commute (splitMatrix κ K x) X) : Commute (torus κ K x (-1)) X := by
  rw [commute_splitMatrix_iff] at h
  rw [torus, ClassicalForm.diagonal_commute_iff]
  intro i j hij
  rw [h i j hij]

variable [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {P : ParabolicPair R} {A : ParabolicPair P.zeroLevi}

theorem SplitFrame.read_sign_iff (B : SplitFrame R F) (hB : B.Respects L)
    {x : Lattice n} (hx : x ∈ L.splitCenter) {m : G} :
    F.read m = torus κ E x (-1) ↔ (R.toUnits m).val = torus κ K x (-1) := by
  have he : B.emb.mapMatrix (torus κ K x (-1)) = torus κ E x (-1) := by
    ext i j
    change B.emb (torus κ K x (-1) i j) = _
    by_cases hij : i = j <;> simp [torus, hij, map_zpow₀]
  have hc := (commute_sign (show Commute (splitMatrix κ E x) B.basis.val from hB x hx)).eq
  constructor
  · intro h
    have ht := B.read m
    rw [h, ← hc, ← he] at ht
    have hv := congrArg (· * (B.basis⁻¹).val) ht
    simp only [mul_assoc, Units.mul_inv, mul_one] at hv
    ext i j
    exact B.emb.injective (congrArg (fun X => X i j) hv)
  · intro h
    have ht := B.read m
    rw [h, he, hc] at ht
    have hv := congrArg ((B.basis⁻¹).val * ·) ht
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hv.symm

theorem SplitMatrices.sign_commute (h : SplitMatrices C P) {x : Lattice n}
    (hx : x ∈ C.splitCenter) {m : P.zeroLeviSubgroup}
    (hm : (R.toUnits (m : G)).val = torus κ K x (-1)) (g : P.zeroLeviSubgroup) :
    Commute m g := by
  have hg := P.toUnits_mem_leviUnits_iff.mpr g.property.1
  have hc := commute_sign (hg.2 _ (h x hx)).symm
  apply Subtype.ext
  apply R.toUnits_injective
  apply Units.ext
  simp only [Subgroup.coe_mul, map_mul, Units.val_mul, hm]
  exact hc.eq

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {ν : A.ComplexDual}

/-- Restrict the refined signs to the outer center and transfer the action
along the principal graph. The two frames can have different coefficient fields. -/
theorem LatticeAction.descend (h : LatticeAction F₁ (P.refinementCoefficient A τ) L χ)
    (B : SplitFrame R F) (B₁ : SplitFrame R F₁) (hB : B.Respects C) (hB₁ : B₁.Respects L)
    (hs : SplitMatrices C P) (hl : C.splitCenter ≤ L.splitCenter)
    (J : PrincipalGraph P.zeroLevi σ (A.normalizedInduction τ ν)) :
    LatticeAction F σ C χ := by
  intro x hx
  obtain ⟨m, hm, hm'⟩ := h x (hl hx)
  let t := (P.refinementZeroLeviEquiv A).symm m
  have ht : (R.toUnits (t.val : G)).val = torus κ K x (-1) :=
    (B₁.read_sign_iff hB₁ (hl hx)).mp hm
  exact ⟨t.val, (B.read_sign_iff hB hx).mpr ht,
    J.induced_scalar (m := t) (hs.sign_commute hx ht) hm'⟩

end ArchimedeanClassical
end Langlands.Endoscopy.GenericIntertwining
