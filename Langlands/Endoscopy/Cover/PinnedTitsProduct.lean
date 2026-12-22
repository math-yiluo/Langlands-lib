import Langlands.Endoscopy.Cover.RootChiParameter
import Langlands.Endoscopy.Generic.Parameter
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-! # The Tits product for a maximal torus inside a pinned matrix L-group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

/-- The complex points of the dual torus in splitting-field coordinates. -/
abbrev SplitDual (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  DualPoints (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))

section

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  (P : SplitPairing F K T I) (b : P.Base)
  {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
  (L : MatrixLGroup W) (j : SplitDual F K T →* ComplexGL L.n)
  (x : I → Multiplicative ℂ →* ComplexGL L.n) (s : W → ComplexGL L.n)

/-- The coweight map of a root datum automorphism is contravariant. -/
def weylOnDual (ω : P.weylGroup) (t : SplitDual F K T) : SplitDual F K T :=
  t.comp ω.val.toHom.coweightMap.toAddMonoidHom.toMultiplicative

/-- The rank-one normalizations and rank-two relations of the pinning. -/
def HasSimpleTitsLifts : Prop :=
  (∀ a ∈ b.support, ∃! m, IsDualSimpleTitsElement L.group P j x a m) ∧
  ∀ m : b.support → ComplexGL L.n,
    (∀ a : b.support, IsDualSimpleTitsElement L.group P j x a (m a)) → ∀ a c : b.support,
    let d := orderOf (RootPairing.weylGroup.ofIdx P a * RootPairing.weylGroup.ofIdx P c)
    ((CoxeterSystem.alternatingWord a c d).map m).prod =
      ((CoxeterSystem.alternatingWord c a d).map m).prod

/-- A matrix realization with a pinned splitting and a Galois-stable Weyl orbit of
identifications of the dual torus. The last condition compares actions on the torus alone. -/
structure IsPinnedRealization : Prop where
  splitting : IsDualSplitting L.group P b j x s
  simple : HasSimpleTitsLifts P b L j x
  continuous : Continuous (fun t : AnalyticDual (torusAction F K T) => j (AnalyticDual.character _ t))
  locallyConstant : IsLocallyConstant s
  stable : ∀ w, ∃ ω : P.weylGroup, ∀ t,
    s w * j t * (s w)⁻¹ = j (weylOnDual P ω⁻¹ (dualAct (torusAction F K T) (q w) t))

/-- The Tits representative of the relative Weyl element at each Weil element. -/
def IsPinnedLift (a : W → ComplexGL L.n) : Prop :=
  ∀ w, ∃ ω, IsGaloisWeylTwist L.group P b (torusAction F K T) q.toMonoidHom j x s w ω (a w)

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} (D : CoverDatum F K T ↥(rootFinset K i))

/-- Existence and uniqueness of the representatives and the pulled-back product of LS 2.1.A. -/
def PinnedProductLaw : Prop :=
  (∀ ω, ∃! m, IsDualTitsElement L.group P b j x ω m) ∧
  (∃! a, IsPinnedLift P b q L j x s a) ∧
  ∀ a, IsPinnedLift P b q L j x s a →
    IsLocallyConstant a ∧ (∀ w, (a w, (1 : W)) ∈ L.group) ∧
      ∀ p, IsBaseGauge D P b p → ∀ u v,
        (a u * s u) * (a v * s v) = j (D.titsValue p (q u, q v)) * (a (u * v) * s (u * v))

end

/-- The factor set in Kaletha (4.1.1) computed from the normalized simple representatives. -/
def PinnedTitsProductStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (I : Type v) [Fintype I] (P : SplitPairing F K T I) [P.IsReduced]
    (_ : IsSplitPairingOf i P) (b : P.Base)
    (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (_ : Function.Surjective q)
    (L : MatrixLGroup W) (j : SplitDual F K T →* ComplexGL L.n)
    (x : I → Multiplicative ℂ →* ComplexGL L.n) (s : W → ComplexGL L.n),
    IsPinnedRealization P b q L j x s → PinnedProductLaw P b q L j x s (CoverDatum.ofRoots hG hi hT)

end Langlands.Endoscopy.Cover
