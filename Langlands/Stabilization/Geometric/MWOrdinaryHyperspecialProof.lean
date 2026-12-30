import Langlands.Stabilization.Geometric.MWOrdinaryHyperspecial

/-! # Comparison on a common enlarged set of places -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

universe u

namespace Langlands.Stabilization

open Descent.GeometricCoefficients Descent.StableCorrespondence Langlands.Stabilization.Geometric
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm

namespace Descent.GeometricCoefficients.Input

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {B C : Input F V} {v : FinitePlace F}

attribute [local instance] localAffine localSchemeAffine localTopology

private theorem levelIn_set (hC : C.Ordinary) {X : Triplet F} (e : C.X = X)
    (hv : (Sum.inr v : Place F) ∉ V) :
    HEq (C.levelIn X e v hv : Set (rationalPoints (localGroup X v))) (C.levelSet v hv) := by
  cases e
  exact heq_of_eq (hC.2.2.2 v hv).symm

private theorem levelIn_open {X : Triplet F} (e : C.X = X)
    (hv : (Sum.inr v : Place F) ∉ V) :
    letI := (atCompletion X.space (.inr v)).reductive.isAffineHom
    letI := isAffine_of_isAffineHom (localGroup X v).X.hom
    letI := rationalPointTopology (AtPlace F (.inr v)) (localGroup X v).X
    IsOpen (C.levelIn X e v hv : Set (rationalPoints (localGroup X v))) := by
  cases e
  exact (C.levels v hv).val.isOpen

private theorem conjugator (conj : UntwistedLevelConjugacyStatement)
    (hB : B.Ordinary) (hC : C.Ordinary) (h : B.RelatedLevels C)
    (hv : (Sum.inr v : Place F) ∉ V) (D : UnitPlace v (localGroup B.X v)) :
    ∃ m : rationalPoints D.adj, D.hp.innerAction.act m '' (B.levels v hv).val.K =
      (C.levelIn B.X h.1.symm v hv : Set _) := by
  let k := AtPlace F (.inr v)
  let L := atCompletion B.X.space (.inr v)
  have hL : L.twist = Iso.refl _ := by
    change (GroupScheme.baseChange (Spec.algebraMap F k)).mapIso B.X.twist = _
    rw [hB.1, Functor.mapIso_refl]
    rfl
  obtain ⟨U, hU, hg⟩ := h.2.2 v hv
  obtain ⟨m, hm⟩ := conj L hL D.hp _ _ hg
  rw [hB.2.2.2 v hv, eq_of_heq (hU.trans (levelIn_set hC h.1.symm hv).symm)] at hm
  exact ⟨m, hm⟩

private theorem pull_unit (unit : HyperspecialUnitStatement.{0,0})
    (haar : HarmonicAnalysis.AdjointInnerHaarStatement.{0})
    (U : Units v) (a : U.Carries) (b : U.OpenTarget) : ∀ x, U.second (U.act x) = U.first x := by
  let k := AtPlace F (.inr v)
  let : ValuativeRel k := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField k := FiniteCompletion.isNonarchimedeanLocalField v
  have := U.D.hp.isConnectedReductive.isAffineHom
  have := isAffine_of_isAffineHom U.G.X.hom
  let := rationalPointTopology k U.G.X
  let := U.D.measurable
  let := U.D.borel
  let := U.D.haar
  exact (unit haar k U.G U.D.adj U.D.p U.D.hp U.D.dg U.K U.K' U.m b a).2.1

/-- Pull back the entire tuple of units before evaluating the first functional. -/
private theorem weighted (unit : HyperspecialUnitStatement.{0,0})
    (haar : HarmonicAnalysis.AdjointInnerHaarStatement.{0})
    {W : Finset (Place F)} {base : ∀ v : ↥(added V W), Units v.val}
    {X : UnramifiedLeviSystem.{0,0,0}} {I Λ : Type} {P : X.EllipticTable I Λ}
    {t : ∀ r, X.endo r → ℂ} {E : X.Expansion} {E' : (X.withTransferred t).Expansion}
    (H : WeightedTransport base P E E') (h : ∀ v, (base v).Carries ∧ (base v).OpenTarget)
    (r : X.Pair) (k : E'.classes r) : E'.weighted r k = E.weighted r (H.τ r k) := by
  rw [H.second, H.change, H.first]
  apply congrArg (H.J r (H.τ r k))
  funext w x
  have ha : (H.Y r w).Carries ∧ (H.Y r w).OpenTarget := by
    by_cases hr : r ∈ Set.range P.pair
    · obtain ⟨j, rfl⟩ := hr
      rw [H.ambient]
      exact h w
    exact H.auxiliary r hr w
  exact pull_unit unit haar _ ha.1 ha.2 x

end Descent.GeometricCoefficients.Input

open Descent.GeometricCoefficients.Input

namespace Descent.GeometricCoefficients.PermittedSetting

variable {F : Type} [Field F] [NumberField F] {x : GeometricSetting F}
    (A : PermittedSetting x)

/-- Remove from the exceptional set precisely the places where the same
local inputs have been supplied separately. -/
private def checked : A.D.StableLevels :=
  { A.R with Vfund := fun i => A.R.Vfund i \ A.R.extra i }

private theorem local_checked (i : ↥A.A.settings) (hi : i ∈ A.Q) : A.checked.LocalInputs i := by
  have H := A.localInputs i hi
  refine ⟨?_, H.discrete, ?_⟩
  · intro v hv
    apply H.good
    rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_union_left _ h
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1
  intro f
  obtain ⟨g, hg, h⟩ := H.data f
  refine ⟨g, hg, h.mono ?_⟩
  intro W hW hV _
  -- Only the exceptional set changes. The rows use the same stable functions and Levi data.
  suffices Nonempty (A.R.ComparisonRows i f g W hV) by
    obtain ⟨r⟩ := this
    exact ⟨⟨r.system, r.T, r.domains, r.t, r.constant, r.unram, r.localData, r.large,
      r.subΓ, r.subΔ, r.first, r.fits, r.auxDomains, r.elliptic, r.t', r.constant',
      r.stable', r.P, r.prime, r.primeRatio, r.support, r.pairs, r.C, r.products,
      r.classes, r.labels, r.ratio, r.rows, r.stable⟩⟩
  apply hW hV
  intro v hv
  by_cases he : v ∈ A.R.extra i
  · exact Or.inr he
  have hv' := (Finset.mem_sdiff.mp hv).2
  have hn : v ∉ A.R.Vram i ∪ A.R.Vfund i := fun ha =>
    (Finset.mem_union.mp (H.good ha)).elim hv' he
  exact Or.inl ⟨fun ha => hn (Finset.mem_union_left _ ha),
    fun ha => hn (Finset.mem_union_right _ ha)⟩

private def large : LargeSetting x where
  A := A.A
  inputs := A.inputs
  member := A.member
  U := A.U
  D := A.D
  R := A.checked
  Q := A.Q
  included := A.included
  localInputs := A.local_checked
  closed := A.closed
  good := by
    apply Finset.union_subset A.ram
    intro v hv
    obtain ⟨hf, he⟩ := Finset.mem_sdiff.mp hv
    exact (Finset.mem_union.mp ((A.localInputs A.i A.included).good
      (Finset.mem_union_right _ hf))).resolve_right he
  products := A.products
  global := A.global
  factors := A.factors

end Descent.GeometricCoefficients.PermittedSetting

private theorem dist_heq {B C : Tests.{0,0}} (e : B = C) (d : Dist B) (d' : Dist C)
    (h : ∀ (f : B.Q) (g : C.Q), HEq f g → d f = d' g) : HEq d d' := by
  cases e
  exact heq_of_eq (LinearMap.ext fun f => h f f HEq.rfl)

attribute [local instance] localAffine localSchemeAffine localTopology

private theorem block_eq (conj : UntwistedLevelConjugacyStatement)
    (unit : HyperspecialUnitStatement.{0,0})
    (haar : HarmonicAnalysis.AdjointInnerHaarStatement.{0})
    (comparison : LargeSetting.Comparison)
    {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} (H : S.OrdinaryUnitInputs) (i j : S.Inner)
    (h : (S.input i.val).RelatedLevels (S.input j.val)) (Z : S.OrdinaryPair i j h.1)
    (p : Z.ζ.Part V) :
    ((Z.A.U.problem Z.A.i).C.invariantBlocks .orbital p -
      (Z.A.U.problem Z.A.i).C.properSum .orbital p).val =
    ((Z.B.U.problem Z.B.i).C.invariantBlocks .orbital p -
      (Z.B.U.problem Z.B.i).C.properSum .orbital p).val := by
  apply comparison Z.D₁ Z.D₂ Z.A.large Z.B.large Z.q p (Z.basis p) (Z.stable p)
  intro W₀
  obtain ⟨E₀, hE₀⟩ := H.integral i j h
  -- The common enlargement must also contain the possible discrepancies of the levels.
  obtain ⟨W, hw, hV, rows⟩ := Z.rows p (W₀ ∪ E₀)
  obtain ⟨D, step⟩ := rows fun v hv hn => hE₀ v hv (fun he => hn (hw (Finset.mem_union_right _ he)))
  choose m hm using fun v => conjugator conj (H.ordinary i) (H.ordinary j) h (outside v) (D v)
  obtain ⟨c, hc, X, t, E, E', Λ, fin, P, ⟨Y⟩, a, b⟩ := step m hm
  refine ⟨W, fun _ hx => hw (Finset.mem_union_left _ hx), hV, X, t, E, E', Y.τ,
    Y.factor, weighted unit haar Y ?_, Λ, fin, P, a, b⟩
  intro v
  refine ⟨?_, levelIn_open h.1.symm (outside v)⟩
  change (D v).hp.innerAction.act (m v * c v) '' ((S.input i.val).levels v.val (outside v)).val.K = _
  rw [show (D v).hp.innerAction.act (m v * c v) =
    (D v).hp.innerAction.act (m v) ∘ (D v).hp.innerAction.act (c v) from
    funext ((D v).hp.innerAction.act_mul_left _ _), Set.image_comp, hc v]
  exact hm v

/-- Compare the two MW evaluations at the original places using equality of each
ordinary residual block on a common test. -/
theorem mwOrdinaryHyperspecial : MWOrdinaryHyperspecialStatement.{u} := by
  intro conj unit haar transfer restriction recursion independent ordinary F _ _ V S H i j h O R he
  obtain ⟨Z⟩ := H.pairs i j h
  obtain ⟨parts, test⟩ := Z.original O R he
  have ma := ((recursion Z.A.A Z.A.inputs).2 Z.A.U.a Z.A.U.extracts).2.1 Z.A.i
  have mb := ((recursion Z.B.A Z.B.inputs).2 Z.B.U.a Z.B.U.extracts).2.1 Z.B.i
  apply dist_heq h.2.1
  intro f g hfg
  obtain ⟨t, ⟨r₁⟩, ⟨r₂⟩⟩ := test f g hfg
  obtain ⟨h₁⟩ := transfer S (Z.A.U.problem Z.A.i) ma parts i O f t r₁
  obtain ⟨h₂⟩ := transfer S (Z.B.U.problem Z.B.i) mb parts j R g t r₂
  rw [(restriction S (Z.A.U.problem Z.A.i) ma parts i O f t h₁).1,
    (restriction S (Z.B.U.problem Z.B.i) mb parts j R g t h₂).1]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun l : Z.T.space →ₗ[ℂ] ℂ => l t)
    (block_eq conj unit haar (ordinary.2 independent) H i j h Z p)

end Langlands.Stabilization
