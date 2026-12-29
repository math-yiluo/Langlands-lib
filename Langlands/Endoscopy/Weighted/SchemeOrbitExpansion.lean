import Langlands.Endoscopy.Weighted.CoarseFixedMass
import Langlands.Endoscopy.Weighted.ArithmeticTwistTrace
import Langlands.Endoscopy.Weighted.DiagonalOrbitTrace

/-! # Orbit expansions from twisted geometric fixed groupoids -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.CategoryTheory.Endofunctor _root_.AlgebraicGeometry
open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology
open Langlands.Ngo.Counting
open scoped CategoryTheory.MonObj Classical
universe u v b w x y z t s
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000

namespace TwistAverage
variable (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
  {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X)

/-- Geometric Frobenius twisted by the inverse Frobenius image of a modification. -/
def geometricTwist (p : geometricPoints k G) (x : RingPoint k X (AlgebraicClosure k)) :
    RingPoint k X (AlgebraicClosure k) :=
  letI := geometricAction k G a
  (geometricFrobeniusOnPoints k G.toGrp p)⁻¹ • pointFrobenius k X x

variable [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

theorem card_eq_arithmeticCount {I : Type*} (D : PointFibres I)
    {C : Type v} [Category.{b} C] [IsGroupoid C]
    (P : CoarseClasses C (RingPoint k X (AlgebraicClosure k))) (p : geometricPoints k G)
    (F : C ⥤ C) (hF : ∀ x, P.point (F.obj x) = geometricTwist k G a p (P.point x))
    (e : D.C ≌ IsoAlgebra F) : D.card = arithmeticCount k G a p := by
  let := geometricAction k G a
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let τ := pointFrobenius k X
  have : Finite {x // geometricTwist k G a p x = x} := (schemeAverage.{u,0} k G X a).1 (σ p)⁻¹
  obtain ⟨hf, hm⟩ := P.fixedMass (geometricTwist k G a p) F hF
  refine (Ngo.Nonstandard.stableCard_equivalence e D.finite hf).trans (hm.trans ?_)
  exact congrArg Nat.cast (Nat.card_congr
    (reverseTwist σ τ (geometricAction_frobenius k G a) p).symm)

end TwistAverage

open TwistAverage
variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (G : CommGroupScheme (Spec (.of k)))
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (a : SchemeAction G.toGrp X)

theorem TwistAverage.characterFrobenius_unique (χ : geometricPoints k G →* (PadicAlgCl ℓ)ˣ)
    {F F' : CharacterOperators ℓ k G a χ} (h : IsCharacterFrobenius ℓ k G a χ F)
    (h' : IsCharacterFrobenius ℓ k G a χ F') : F = F' := by
  funext i
  exact LinearEquiv.ext fun v => Subtype.ext ((h i v).trans (h' i v).symm)

namespace InvariantCut
open GMFamily MeasureTheory Nonstandard InvariantFrame
variable [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {h : InvariantCut σ M} {T : LeviRootRow (h.fixedSpaces e) ⊤}
  {B : LeviBlock.{w,x,y} T} {A : B.Cells} {S : Type s} [AddCommGroup S] [Finite S]
  {χ : AddChar S ℂ} {d : ℝ} {Y : A.ClassLabels χ d} {N : h.Interval}
  {Q : Finset (ambient e σ)} {c : ℂ} {q : ℕ} {ξ : ambient e σ}
  {H : Type z} [CommGroup H] {Z : CentralizerQuotient H} {n : ℕ}

/-- Build the orbit expansion from geometric fixed groupoid equivalences and
Frobenius restrictions on the simultaneous character spaces. -/
def OrbitExpansion.ofScheme (j : PadicAlgCl ℓ ≃+* ℂ) (idx : Classes k G ≃* Multiplicative S)
    (r : S → geometricPoints k G)
    (hr : ∀ l, (idx (Langlands.GroupTheory.twistClass
      (geometricFrobeniusOnPoints k G.toGrp) (r l))).toAdd = l)
    (F : ∀ ψ, CharacterOperators ℓ k G a (arithmeticCharacter ℓ k G j idx ψ))
    (hF : ∀ ψ, IsCharacterFrobenius ℓ k G a (arithmeticCharacter ℓ k G j idx ψ) (F ψ))
    (hs : c * ZLattice.covolume (faceLattice e N) volume = Z.factor)
    (O : ∀ l, FaceOrbits.{w,x,y,z,t,s} Y N Q q ξ Z n l)
    {C : Type v} [Category.{b} C] [IsGroupoid C]
    (P : CoarseClasses C (RingPoint k X (AlgebraicClosure k))) (L : S → C ⥤ C)
    (hL : ∀ l x, P.point ((L l).obj x) = geometricTwist k G a (r l) (P.point x))
    (E : ∀ l, (O l).table.fibres.C ≌ IsoAlgebra (L l)) :
    OrbitExpansion.{w,x,y,z,t,s} Y N Q c q ξ Z n
      (fun ψ => j (characterTrace ℓ k G a (arithmeticCharacter ℓ k G j idx ψ) (F ψ))) where
  scale := hs
  orbits := O
  traces := by
    let := Fintype.ofFinite S
    obtain ⟨F', hF', he⟩ := arithmetic_expansion ℓ k G a j idx r hr
    have h : F' = F := funext fun ψ => characterFrobenius_unique ℓ k G a _ (hF' ψ) (hF ψ)
    subst F'
    exact fun l => (he l).trans (card_eq_arithmeticCount k G a (O l).table.fibres
      P (r l) (L l) (hL l) (E l)).symm

end InvariantCut
end Langlands.Endoscopy.Weighted
