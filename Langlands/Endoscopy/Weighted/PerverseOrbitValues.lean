import Langlands.Endoscopy.Weighted.SchemeOrbitExpansion
import Langlands.Endoscopy.Weighted.DiagonalOrbitValues
import Langlands.Endoscopy.Weighted.CharacterStalk
import Langlands.Endoscopy.Weighted.PerverseTwistedSum

/-! # Orbit values from character stalks and perverse comparison on an open -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.CategoryTheory.Endofunctor _root_.AlgebraicGeometry
open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology
open Langlands.Ngo.Counting Langlands.Henniart.Laumon Langlands.Geometry.Perverse
open scoped CategoryTheory.MonObj Classical
universe u v b w x y z t s
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (G : CommGroupScheme (Spec (.of k)))
  {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (a : SchemeAction G.toGrp Y) (j : PadicAlgCl ℓ ≃+* ℂ)

namespace WeilTrace
attribute [local instance 30000] adicDerived
variable (χ : geometricPoints k G →* (PadicAlgCl ℓ)ˣ) {I₀ : Type*} [Fintype I₀]

section
variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom]
private local instance : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
private local instance : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
private local instance : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

/-- A character stalk and a family of fine summands at one rational point, with
perverse comparison on an open of the base. -/
def OpenCharacterAt (r : I₀ → ℕ) (fine : I₀ → ℂ) : Prop :=
  ∃ (x : X.left.finitePoints) (y : X.hom.fieldPoints (FiniteField.galoisExtension k 1))
    (K : Db ℓ X.left) (F : I₀ → WeilComplex k ℓ X.left),
    y.1.base (IsLocalRing.closedPoint _) = x.1 ∧ CharacterStalk ℓ G a X x K χ ∧
    OpenSum ℓ X K r F ∧ ∀ i, j ((F i).traceFunction 1 y) = fine i
end

/-- Existence of a base carrying a character comparison with given fine traces. -/
def OpenCharacter (r : I₀ → ℕ) (fine : I₀ → ℂ) : Prop :=
  ∃ (X : Over (Spec (.of k))) (_ : LocallyOfFiniteType X.hom) (_ : QuasiCompact X.hom)
    (_ : IsSeparated X.hom), OpenCharacterAt ℓ G a j χ X r fine

variable {ℓ G a j χ}

theorem OpenCharacter.trace {r : I₀ → ℕ} {fine : I₀ → ℂ} (h : OpenCharacter ℓ G a j χ r fine)
    {F : CharacterOperators ℓ k G a χ} (hF : IsCharacterFrobenius ℓ k G a χ F) :
    j (characterTrace ℓ k G a χ F) = ∑ i, (Nat.card k : ℂ) ^ r i * fine i := by
  obtain ⟨X, hX, hq, hs, x, y, K, L, hy, hk, hL, hf⟩ := h
  rw [← hk.trace hF y hy]
  exact (hL.map_trace_one y j.toRingHom).trans
    (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (hf i))

end WeilTrace

namespace InvariantCut
open TwistAverage GMFamily MeasureTheory Nonstandard InvariantFrame WeilTrace
variable [Fact (ringChar k).Prime] [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {h : InvariantCut σ M} {T : LeviRootRow (h.fixedSpaces e) ⊤}
  {B : LeviBlock.{w,x,y} T} {A : B.Cells} {S : Type s} [AddCommGroup S] [Finite S]
  {χ : AddChar S ℂ} {d : ℝ} {R : A.ClassLabels χ d} {N : h.Interval}
  {Q : Finset (ambient e σ)} {c : ℂ} {q : ℕ} {ξ : ambient e σ}
  {H : Type z} [CommGroup H] {Z : CentralizerQuotient H} {n : ℕ}

/-- The fixed groupoids supply all Fourier equations. The perverse comparisons are
needed only at the specified characters, with a possibly different index set for each. -/
theorem orbitValues_of_perverse (idx : Classes k G ≃* Multiplicative S)
    (r : S → geometricPoints k G)
    (hr : ∀ l, (idx (Langlands.GroupTheory.twistClass
      (geometricFrobeniusOnPoints k G.toGrp) (r l))).toAdd = l)
    (hs : c * ZLattice.covolume (faceLattice e N) volume = Z.factor)
    (O : ∀ l, FaceOrbits.{w,x,y,z,t,s} R N Q q ξ Z n l)
    {C : Type v} [Category.{b} C] [IsGroupoid C]
    (P : CoarseClasses C (RingPoint k Y (AlgebraicClosure k))) (L : S → C ⥤ C)
    (hL : ∀ l x, P.point ((L l).obj x) = geometricTwist k G a (r l) (P.point x))
    (E : ∀ l, (O l).table.fibres.C ≌ IsoAlgebra (L l)) (hq : Nat.card k = q)
    {J : Type*} (ψ : J → AddChar S ℂ) {I : J → Type*} [∀ i, Fintype (I i)]
    (m : ∀ i, I i → ℕ) (fine : ∀ i, I i → ℂ)
    (hc : ∀ i, OpenCharacter ℓ G a j (arithmeticCharacter ℓ k G j idx (ψ i)) (m i) (fine i)) :
    Nonempty (OrbitValues.{w,x,y,z,t} R N Q c q ξ n ψ
      (fun i => ∑ b, (q : ℂ) ^ (m i b) * fine i b)) := by
  let := Fintype.ofFinite S
  obtain ⟨F, hF, _⟩ := arithmetic_expansion ℓ k G a j idx r hr
  refine ⟨{ G := H, C := Z,
            table := fun t => j (characterTrace ℓ k G a (arithmeticCharacter ℓ k G j idx t) (F t)),
            counts := OrbitExpansion.ofScheme ℓ k G a j idx r hr F hF hs O P L hL E,
            realizes := ?_ }⟩
  intro i
  exact ((hc i).trace (hF (ψ i))).trans (by rw [hq])

end InvariantCut
end Langlands.Endoscopy.Weighted
