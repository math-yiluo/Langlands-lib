import Langlands.Endoscopy.Cover.PinnedTitsProduct

/-! # Kaletha's canonical L-embedding for a maximal torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

section

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {ρ : Representation ℤ Γ M} (t : TwoCocycle ρ)
  {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)

/-- Pull back the Galois form of the torus L-group to the Weil group. -/
def weilPullback : Subgroup (TorusLGroup t × W) where
  carrier := {y | y.1.right = q y.2}
  one_mem' := (map_one q).symm
  mul_mem' := fun {y z} hy hz => by
    change y.1.right * z.1.right = q (y.2 * z.2)
    rw [map_mul, show y.1.right = q y.2 from hy, show z.1.right = q z.2 from hz]
  inv_mem' := fun {y} hy => by
    change y.1.right⁻¹ = q y.2⁻¹
    rw [map_inv, show y.1.right = q y.2 from hy]

/-- The point with dual component `z` over `w`. -/
def weilPoint (z : AnalyticDual ρ) (w : W) : weilPullback t q := ⟨(⟨z, q w⟩, w), rfl⟩

/-- Twisting by a parameter identifies the ordinary and twisted Weil forms. -/
def ParameterTwist (φ : ParameterLift t q)
    (e : weilPullback (1 : TwoCocycle ρ) q ≃ₜ* weilPullback t q) : Prop :=
  ∀ z w, e (weilPoint 1 q z w) = weilPoint t q (z * (φ.val w).left) w

end

section

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {i : T.toGrp ⟶ G}
  {D : CoverDatum F K T ↥(rootFinset K i)} (C : D.TitsSystem)
  (P : SplitPairing F K T I) (b : P.Base)
  {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
  (L : MatrixLGroup W) (j : SplitDual F K T →* ComplexGL L.n)
  (x : I → Multiplicative ℂ →* ComplexGL L.n) (s : W → ComplexGL L.n)

/-- Formula (4.1.1) as a continuous injection over the Weil group. -/
def IsCanonicalEmbedding (p : D.Gauge) (η : weilPullback (C.cocycle p) q →ₜ* L.group) : Prop :=
  IsBaseGauge D P b p ∧ Function.Injective η ∧
  ∃ a, IsPinnedLift P b q L j x s a ∧ ∀ z w,
    (η (weilPoint (C.cocycle p) q z w)).val = (j (AnalyticDual.character _ z) * a w * s w, w)

/-- Simultaneous change of pinning by `g` and of the Borel at the source by `μ`. -/
def RelatedPinnings (b' : P.Base) (j' : SplitDual F K T →* ComplexGL L.n)
    (x' : I → Multiplicative ℂ →* ComplexGL L.n) (s' : W → ComplexGL L.n) : Prop :=
  ∃ (g : L.dual) (μ : P.weylGroup),
    (∀ a, a ∈ b'.support ↔ P.weylGroupToPerm μ a ∈ b.support) ∧
    (∀ t, j' t = g.val * j (weylOnDual P μ t) * g.val⁻¹) ∧
    (∀ a ∈ b'.support, ∀ c, x' a c = g.val * x (P.weylGroupToPerm μ a) c * g.val⁻¹) ∧
    ∀ w, s' w = g.val * s w * g.val⁻¹

/-- Canonicity up to dual conjugacy after the explicit transition between base gauges. -/
def CanonicalEmbeddingLaw : Prop :=
  (∃! p, IsBaseGauge D P b p) ∧
  ∀ p, IsBaseGauge D P b p →
    (∃! η, IsCanonicalEmbedding C P b q L j x s p η) ∧
    (∀ φ : ParameterLift (C.cocycle p) q, ∃! e, ParameterTwist (C.cocycle p) q φ e) ∧
    ∀ η, IsCanonicalEmbedding C P b q L j x s p η → ∀ b' j' x' s',
      IsPinnedRealization P b' q L j' x' s' → RelatedPinnings P b L j x s b' j' x' s' →
      ∀ r η', IsCanonicalEmbedding C P b' q L j' x' s' r η' →
        ∃ h : L.dual, ∀ z w,
          η' (weilPoint (C.cocycle r) q (z * D.gaugeChange p r (q w)) w) =
            L.includeDual h * η (weilPoint (C.cocycle p) q z w) * (L.includeDual h)⁻¹

end

/-- Kaletha, §4.1 and Construction 2.8.3, in the pinned matrix model. -/
def CanonicalEmbeddingStatement : Prop :=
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
    IsPinnedRealization P b q L j x s → ∀ C : (CoverDatum.ofRoots hG hi hT).TitsSystem,
      CanonicalEmbeddingLaw C P b q L j x s

end Langlands.Endoscopy.Cover
