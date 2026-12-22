import Langlands.Endoscopy.Cover.CanonicalEmbedding
import Langlands.GroupScheme.Rational.ClassFunctionsTorusSeparationReduction
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Rational.TitsBraidProof
import Langlands.GroupScheme.Rational.AdjacentSimpleRootCommutator

/-! # Pinned complex dual groups realized in a matrix L-group

A pinned complex dual group of a root pairing `P` with base `b`, in the splitting-field
coordinates of `Endoscopy.Cover`, realized faithfully in the dual group `L.dual ⊆ GL_n(ℂ)` of a
matrix L-group `L`. The matrix data `j`, `x` entering `IsPinnedRealization` are derived from the
pinning; the geometric inputs are stated as separate propositions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

section

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  (P : SplitPairing F K T I) (b : P.Base)
  {W : Type w} [Group W] (L : MatrixLGroup W)

/-- A pinned complex dual group of `(P, b)` realized in `L`:

* `group` is an affine group scheme over `ℂ` with a split pinning `pinning`
  `(T̂, B̂, {X_a})`, so `group` is connected reductive with split maximal torus `T̂`;
* `rep` is a faithful matrix representation (a closed immersion into `GL_n`) whose image on
  complex points is the dual group `L.dual` of `L`;
* `datum` is an isomorphism of the root datum of `(group, T̂)` onto the dual `P.flip` of `P`,
  carrying `X^*(T̂)` to `Y = X_*(T_K)` and the roots of `T̂` to the coroots of `P`, and it
  matches the simple roots of the pinning with the base `b`;
* `torusPoint` identifies `Hom(Y, ℂ^×)` with the complex points of `T̂` through `datum`:
  the character `χ` takes at `torusPoint t` the value `t(datum χ)`. Since characters separate
  the points of a split torus, `torusPoint` is determined by this property. -/
structure PinnedDualGroup where
  group : GroupScheme (Spec (CommRingCat.of ℂ))
  [affine : IsAffineHom group.X.hom]
  pinning : SplitPinning group
  rep : MatrixRepresentation group (Fin L.n)
  isClosedSubgroup : IsClosedSubgroup rep
  datum : RootPairing.Equiv pinning.rootDatum P.flip
  mem_base_iff : ∀ a, a ∈ pinning.base.support ↔ datum.indexEquiv a ∈ b.support
  dual_eq : L.dual = (rep.rationalMatrix : rationalPoints group →* ComplexGL L.n).range
  torusPoint : SplitDual F K T →* rationalPoints pinning.torus.toGrp
  characterValues_torusPoint : ∀ (t : SplitDual F K T) (χ : characterLattice pinning.torus),
    characterValues (torusPoint t) (Multiplicative.ofAdd χ) =
      ((t (Multiplicative.ofAdd (datum.weightMap χ)) : ℂˣ) : ℂ)

attribute [instance] PinnedDualGroup.affine

namespace PinnedDualGroup

variable {P b L} (D : PinnedDualGroup P b L)

/-- The matrix of a complex point of the dual group. -/
def matrix : rationalPoints D.group →* ComplexGL L.n := D.rep.rationalMatrix

/-- The embedding `j : Hom(Y, ℂ^×) → GL_n(ℂ)` of the dual torus. -/
def torusEmbedding : SplitDual F K T →* ComplexGL L.n :=
  D.matrix.comp ((rationalPoints.map D.pinning.inclusion).comp D.torusPoint)

/-- The complex points `c ↦ x_a(c)` of the normalized root map of a simple root `a` of the
pinning (the root map whose differential is the pinned root vector `X_a`). -/
def simpleRootPoint (a : D.pinning.base.support) : Multiplicative ℂ →* rationalPoints D.group :=
  MonoidHom.mk'
    (fun c => (D.pinning.normalizedSimpleRootParametrizations a).toRootParametrization.rationalPoint
      (Multiplicative.toAdd c))
    fun _ _ =>
      (D.pinning.normalizedSimpleRootParametrizations a).toRootParametrization.rationalPoint_add _ _

/-- The simple root homomorphisms `x_i : ℂ → GL_n(ℂ)` indexed by the simple coroots of `P`;
off the base they are trivial. -/
def rootEmbedding (i : I) : Multiplicative ℂ →* ComplexGL L.n :=
  if h : D.datum.indexEquiv.symm i ∈ D.pinning.base.support then
    D.matrix.comp (D.simpleRootPoint ⟨_, h⟩)
  else 1

/-- Matrices of complex points of the dual group lie in `L` over `1`. -/
theorem matrix_mem_group (g : rationalPoints D.group) : (D.matrix g, (1 : W)) ∈ L.group := by
  have h : D.matrix g ∈ L.dual := by
    rw [D.dual_eq]
    exact ⟨g, rfl⟩
  exact h

theorem matrix_injective : Function.Injective D.matrix := by
  have := D.isClosedSubgroup.mono_overHom
  exact D.rep.rationalMatrix_injective

theorem torusPoint_injective : Function.Injective D.torusPoint := by
  intro t t' h
  apply MonoidHom.ext
  intro y
  obtain ⟨χ, hχ⟩ := D.datum.bijective_weightMap.2 (Multiplicative.toAdd y)
  have hy : y = Multiplicative.ofAdd (D.datum.weightMap χ) := by
    rw [hχ, ofAdd_toAdd]
  have h1 := D.characterValues_torusPoint t χ
  have h2 := D.characterValues_torusPoint t' χ
  rw [h] at h1
  rw [hy]
  exact Units.ext (h1.symm.trans h2)

theorem inclusion_map_injective :
    Function.Injective (rationalPoints.map D.pinning.inclusion) := by
  have hc : IsClosedSubgroup D.pinning.inclusion := D.pinning.isMaximalTorus.2.1
  have := hc.mono_overHom
  intro x y h
  rw [rationalPoints.map_apply, rationalPoints.map_apply] at h
  exact (cancel_mono _).mp h

theorem torusEmbedding_injective : Function.Injective D.torusEmbedding := by
  intro t t' h
  have h' : D.matrix (rationalPoints.map D.pinning.inclusion (D.torusPoint t)) =
      D.matrix (rationalPoints.map D.pinning.inclusion (D.torusPoint t')) := h
  exact D.torusPoint_injective (D.inclusion_map_injective (D.matrix_injective h'))

theorem mem_pinning_base {i : I} (hi : i ∈ b.support) :
    D.datum.indexEquiv.symm i ∈ D.pinning.base.support :=
  (D.mem_base_iff _).mpr (by simpa using hi)

theorem rootEmbedding_of_mem {i : I} (hi : i ∈ b.support) :
    D.rootEmbedding i = D.matrix.comp (D.simpleRootPoint ⟨_, D.mem_pinning_base hi⟩) := by
  rw [rootEmbedding, dite_eq_left (D.mem_pinning_base hi)]

theorem rootEmbedding_injective {i : I} (hi : i ∈ b.support) :
    Function.Injective (D.rootEmbedding i) := by
  rw [D.rootEmbedding_of_mem hi]
  intro c d h
  have h' := (D.pinning.normalizedSimpleRootParametrizations
    ⟨_, D.mem_pinning_base hi⟩).toRootParametrization.rationalPoint_injective
      (D.matrix_injective h)
  exact Multiplicative.toAdd.injective h'

/-- The root `a` of the pinning takes at `torusPoint t` the value `t(a^∨)` of the coroot
of `P` matched with `a`. -/
theorem charValue_torusPoint (i : I) (t : SplitDual F K T) :
    VectorGroup.charValue (D.pinning.rootDatum.root (D.datum.indexEquiv.symm i))
        (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) (D.torusPoint t) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        ((t (Multiplicative.ofAdd (P.coroot i)) : ℂˣ) : ℂ) := by
  have h1 := D.characterValues_torusPoint t (D.pinning.rootDatum.root (D.datum.indexEquiv.symm i))
  have h2 : D.datum.weightMap (D.pinning.rootDatum.root (D.datum.indexEquiv.symm i)) =
      P.coroot i := by
    have := congrFun D.datum.root_weightMap (D.datum.indexEquiv.symm i)
    simpa using this
  rw [h2] at h1
  rw [← h1, characterValues_eq_affinePointsEquiv, VectorGroup.charValue]
  exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) _).symm

/-- The simple root homomorphisms are root homomorphisms of the simple coroots for `j(T̂)`. -/
theorem isDualRootHom {i : I} (hi : i ∈ b.support) :
    IsDualRootHom L.group D.torusEmbedding (P.coroot i) (D.rootEmbedding i) := by
  refine ⟨fun c => ?_, fun t c => ?_⟩
  · rw [D.rootEmbedding_of_mem hi]
    exact D.matrix_mem_group _
  · rw [D.rootEmbedding_of_mem hi]
    have key := (D.pinning.normalizedSimpleRootParametrizations
      ⟨_, D.mem_pinning_base hi⟩).torus_equivariant (Over.mk (𝟙 _)) (D.torusPoint t)
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (Multiplicative.toAdd c))
    rw [D.charValue_torusPoint i t, ← map_mul] at key
    simp only [MonoidHom.comp_apply, torusEmbedding, simpleRootPoint, MonoidHom.mk'_apply,
      rationalPoints.map_apply, toAdd_ofAdd]
    rw [← map_inv, ← map_mul, ← map_mul]
    exact congrArg D.matrix key

end PinnedDualGroup

variable [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))

/-- `s` is a section `w ↦ s(w) × w` of `L → W` acting on the pinned dual group `D` by pinned
algebraic automorphisms compatibly with the Galois action on `T`: `s` is a locally constant
homomorphism and, for each `w`, conjugation by `s(w)` is the matrix form of an automorphism
`θ` of the pinned group whose action on `X^*(T̂) ≅ Y` is the action of `q(w)` on `Y` up to an
element `ω` of the Weyl group of `P`. -/
structure IsPinnedWeilSection (D : PinnedDualGroup P b L) (s : W → ComplexGL L.n) : Prop where
  mem : ∀ w, (s w, w) ∈ L.group
  map_mul : ∀ w w', s (w * w') = s w * s w'
  locallyConstant : IsLocallyConstant s
  pinned : ∀ w, ∃ θ : D.pinning.Iso D.pinning,
    (∀ g, D.matrix (rationalPoints.map θ.groupIso.hom g) = s w * D.matrix g * (s w)⁻¹) ∧
    ∃ ω : P.weylGroup, ∀ χ : characterLattice D.pinning.torus,
      D.datum.weightMap ((characterLattice.congr θ.torusIso).symm χ) =
        torusAction F K T (q w)⁻¹ ((ω⁻¹ : P.weylGroup).val.toHom.coweightMap
          (D.datum.weightMap χ))

end

/-- The complex points of `L.dual` centralizing the torus `j(T̂)` lie in `j(T̂)`. -/
def PinnedDualGroup.CentralizerStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) (P : SplitPairing F K T I)
    (b : P.Base) (W : Type w) [Group W] (L : MatrixLGroup W) (D : PinnedDualGroup P b L)
    (g : ComplexGL L.n), (g, (1 : W)) ∈ L.group →
      (∀ t, g * D.torusEmbedding t = D.torusEmbedding t * g) → g ∈ D.torusEmbedding.range

/-- A nonzero `y ∈ Y` admits a nontrivial (abstract) root homomorphism `ℂ → L.dual` for the
torus `j(T̂)` exactly when `y` is a coroot of `P`. -/
def PinnedDualGroup.RootsStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) (P : SplitPairing F K T I)
    (b : P.Base) (W : Type w) [Group W] (L : MatrixLGroup W) (D : PinnedDualGroup P b L)
    (y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)), y ≠ 0 →
      ((∃ u, u ≠ 1 ∧ IsDualRootHom L.group D.torusEmbedding y u) ↔ y ∈ Set.range P.coroot)

/-- Each simple coroot has a dual Tits element `x_i(1) u(-1) x_i(1)` acting as the simple
reflection. -/
def PinnedDualGroup.SimpleTitsExistsStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) (P : SplitPairing F K T I)
    (b : P.Base) (W : Type w) [Group W] (L : MatrixLGroup W) (D : PinnedDualGroup P b L),
    ∀ i ∈ b.support, ∃ m, IsDualSimpleTitsElement L.group P D.torusEmbedding D.rootEmbedding i m

/-- The dual Tits element of a simple coroot is unique among all admitted (abstract) negative
root homomorphisms `u`. -/
def PinnedDualGroup.SimpleTitsUniqueStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) (P : SplitPairing F K T I)
    (b : P.Base) (W : Type w) [Group W] (L : MatrixLGroup W) (D : PinnedDualGroup P b L),
    ∀ i ∈ b.support, ∀ m m',
      IsDualSimpleTitsElement L.group P D.torusEmbedding D.rootEmbedding i m →
      IsDualSimpleTitsElement L.group P D.torusEmbedding D.rootEmbedding i m' → m = m'

/-- The dual Tits elements of the simple coroots satisfy the braid relations. -/
def PinnedDualGroup.BraidStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) (P : SplitPairing F K T I)
    (b : P.Base) (W : Type w) [Group W] (L : MatrixLGroup W) (D : PinnedDualGroup P b L),
    ∀ m : b.support → ComplexGL L.n,
      (∀ a : b.support,
        IsDualSimpleTitsElement L.group P D.torusEmbedding D.rootEmbedding a (m a)) →
      ∀ a c : b.support,
        let d := orderOf (RootPairing.weylGroup.ofIdx P a * RootPairing.weylGroup.ofIdx P c)
        ((CoxeterSystem.alternatingWord a c d).map m).prod =
          ((CoxeterSystem.alternatingWord c a d).map m).prod

/-- The torus embedding is continuous for the evaluation topology of the analytic dual. -/
def PinnedDualGroup.ContinuityStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) (P : SplitPairing F K T I)
    (b : P.Base) (W : Type w) [Group W] (L : MatrixLGroup W) (D : PinnedDualGroup P b L),
    Continuous (fun t : AnalyticDual (torusAction F K T) =>
      D.torusEmbedding (AnalyticDual.character _ t))

/-- A pinned Weil section permutes the simple root homomorphisms and acts on `j(T̂)` as the
Galois action on `T̂` up to an element of the Weyl group. -/
def PinnedDualGroup.WeilSectionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) (P : SplitPairing F K T I)
    (b : P.Base) (W : Type w) [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
    (L : MatrixLGroup W) (D : PinnedDualGroup P b L) (s : W → ComplexGL L.n),
    IsPinnedWeilSection P b L q D s →
      (∀ w, ∀ i ∈ b.support, ∃ i' ∈ b.support, ∀ c,
        s w * D.rootEmbedding i c * (s w)⁻¹ = D.rootEmbedding i' c) ∧
      ∀ w, ∃ ω : P.weylGroup, ∀ t,
        s w * D.torusEmbedding t * (s w)⁻¹ =
          D.torusEmbedding (weylOnDual P ω⁻¹ (dualAct (torusAction F K T) (q w) t))

/-- The separately stated inputs give a pinned realization for every pinned dual group with a
pinned Weil section. -/
theorem PinnedDualGroup.isPinnedRealization
    (hC : PinnedDualGroup.CentralizerStatement.{u, v, w})
    (hR : PinnedDualGroup.RootsStatement.{u, v, w})
    (hE : PinnedDualGroup.SimpleTitsExistsStatement.{u, v, w})
    (hU : PinnedDualGroup.SimpleTitsUniqueStatement.{u, v, w})
    (hB : PinnedDualGroup.BraidStatement.{u, v, w})
    (hT : PinnedDualGroup.ContinuityStatement.{u, v, w})
    (hW : PinnedDualGroup.WeilSectionStatement.{u, v, w})
    {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
    {P : SplitPairing F K T I} {b : P.Base}
    {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)}
    {L : MatrixLGroup W} (D : PinnedDualGroup P b L) {s : W → ComplexGL L.n}
    (hs : IsPinnedWeilSection P b L q D s) :
    IsPinnedRealization P b q L D.torusEmbedding D.rootEmbedding s := by
  have hW' := hW F K T I P b W q L D s hs
  refine ⟨⟨fun t => D.matrix_mem_group _, D.torusEmbedding_injective,
    fun g hg hc => hC F K T I P b W L D g hg hc, fun y hy => hR F K T I P b W L D y hy,
    fun i hi => D.isDualRootHom hi, fun i hi => D.rootEmbedding_injective hi,
    hs.mem, hs.map_mul, fun w t => ?_, hW'.1⟩,
    ⟨fun a ha => ?_, hB F K T I P b W L D⟩, hT F K T I P b W L D, hs.locallyConstant, hW'.2⟩
  · obtain ⟨ω, hω⟩ := hW'.2 w
    exact ⟨_, hω t⟩
  · obtain ⟨m, hm⟩ := hE F K T I P b W L D a ha
    exact ⟨m, hm, fun m' hm' => hU F K T I P b W L D a ha m' m hm' hm⟩

end Langlands.Endoscopy.Cover
