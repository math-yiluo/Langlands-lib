import Langlands.Stabilization.Geometric.Descent.ProjectedTransport
import Langlands.Stabilization.Geometric.Descent.MeasuredOrbitRows

/-! # Preservation of unipotent rows by equality of masses at nonzero weight -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {f : RawInvariant χ S}

open DistributionBasis.Block

namespace RawInvariant

/-- Compare realized rows over a given semisimple image only when the
semisimple weight is nonzero. -/
def AgreesOver (f : RawInvariant χ S) (e : A.Γ) (K : ∀ i, Levels (G.component i).G) : Prop :=
  ∀ y z : InvariantRow A, A.semisimple y.label = A.semisimple e →
    f.Realized y → f.Realized z → y.rep.pair.Meets S (K y.rep.i) →
    z.rep.pair.Meets S (K z.rep.i) → SameRationalClass q S K y.key z.key →
    invariantWeight (G.component y.rep.i).reductive S (K y.rep.i) y.rep.s ≠ 0 →
    y.mass K = z.mass K

theorem ProjectsOver.agreesOver (hp : f.ProjectsOver C e K) : f.AgreesOver (q := q) e K := by
  intro y z he hy hz hm hn h hw
  have hell := ((invariantWeight_ne_zero_iff _ _ _ _).mp hw).1
  have ht := y.rep.mem_Γell A ((elliptic_iff_isElliptic _ _ y.rep.jordan.1).mpr hell)
  exact (hp _ ht he).mass_eq rationalComponentRatio hy hz rfl hm hn h

theorem AgreesOver.rescale (hp : f.AgreesOver (q := q) e K) (w : A.Γ → ℂˣ) :
    f.AgreesOver (q := q) (A := A.rescale w) e K := by
  intro y z he hy hz hm hn h hw
  have eq := hp (InvariantRow.restore w y) (InvariantRow.restore w z) he hy hz hm hn h hw
  rw [InvariantRow.restore_mass w y rfl, InvariantRow.restore_mass w z h.label_eq.symm] at eq
  exact mul_left_cancel₀ (w y.label).ne_zero eq

theorem AgreesOver.onBlocks {a : χ.OrbitalClass S}
    (hp : f.AgreesOver (q := q) (A.orbital a) K) (L : ∀ p c, A.Block p c) :
    f.AgreesOver (q := q) ((assemble L).orbital a) K := by
  intro y z he hy hz hm hn h hw
  exact hp (y.relabel (fun c => assemble_orbital L c)) (z.relabel (fun c => assemble_orbital L c))
    he hy hz hm hn h hw

end RawInvariant

namespace InvariantTerm

variable {X : InvariantTerm.{u,v,w,r} A e} {a : RawInvariant X.character S}
    {hb : UnipotentBoundedStatement.{u}} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {M : UnipotentIndices.Ratios X.D X.l hb hS}
    {hc : RationalComponentRatioStatement.{u}} {hK : HyperspecialOutside S (K X.i)}
    {hs : BoundedOutside S X.s}
    (R : X.RawComparison K hc hK hs M f a) (hp : f.AgreesOver (q := q) e K)
    (hell : IsElliptic (G.component X.i).reductive X.s)
    (N : NormalizedRows M.lifts (X.H.indices S X.l))

include R hp hell in
/-- For a bounded elliptic lift, equality of masses in each simultaneous
class suffices to transport the raw unipotent coefficients. -/
theorem RawComparison.preserves_of_agrees (L : X.DescendantLevels K)
    (ho : UnipotentOutsideStatement.{u}) (ha : AdelicLevels (K X.i))
    (hr : M.ConstantOnOrbits X.d) (ht : ∀ b, X.d.Transportable (N.lift b)) :
    X.PreservesRows N a := by
  intro g l hl b c hbc
  refine ⟨?_, X.d.transport_normalized X.compatible N hr (ht b) hbc⟩
  have he := (X.d.translatedLabel_iff X.compatible l _ _ (ht b) (N.detects c)).mpr hbc
  rw [X.compatible.action_projection] at he
  have hrat := hr N b c ⟨l, (X.compatible.translate_eq_iff _ _ _).mp he⟩
  have h := X.sameRationalClass_of_conjugateAt N hc hK hs b c g l hl hbc
  have hg := L.level
  unfold image at hg
  rw [(q.toCentralExtension.componentQuotient X.i).levelLifts_eq hS hK hs] at hg
  have hw := (invariantWeight_ne_zero_iff _ S (K X.i) X.s).mpr ⟨hell, L.g, hg.2⟩
  have hm := L.pair_meets hb ho hS ha hc hK hs
  choose m t z hratio hmeasure hraw using fun j => R j (hm j)
  let y : ↥(UnipotentIndices X.H S X.l) → InvariantRow A := fun j =>
    ⟨X.pairOrbit (X.pairAt hc j) hS hK hs (hm j), m j, t j, hratio j, f _ (m j)⟩
  have hy (j) : (y j).mass K =
      (X.pairAt hc j).rawMass S q.kernel (K X.i) (M.rawAt a j) (M.ratio j) :=
    ((y j).descent K X.R M.lifts (M.rawAt a) j N X.compatible X.jordan X.basis
      (X.pairOrbit_block _ hS hK hs (hm j)) (p := X.pairAt hc j)
      ⟨rfl, z j, hmeasure j, hraw j⟩).2
  have heq := hp (y b) (y c) (X.pairOrbit_semisimple _ hS hK hs (hm b)) rfl rfl (hm b) (hm c) h hw
  rw [hy b, hy c] at heq
  rw [X.rawMass_eq N hc hK hs ht b, X.rawMass_eq N hc hK hs ht c,
    X.multiplicity_eq N hc hK hs ht b c h, hrat] at heq
  exact (mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (X.multiplicity_ne_zero N c)) hw)
    (mul_right_cancel₀ (M.ratio c).ne_zero heq)).symm

end InvariantTerm

namespace MeasuredOrbit

variable {a : χ.OrbitalClass S} {d : RationalFibre q (A.semisimple (A.orbital a))}
    {p : RationalFibre.BoundedRep K d} (X : MeasuredOrbit.{u,v,w,r} p)

variable {s : X.D.Γ → ℂˣ} {w : A.Γ → ℂˣ}
    (hs : X.D.FixesRegular s) (hw : A.FixesRegular w)
    (I : ((X.R.rescaleDescendant hs).rescale hw).BlockInput
      (A.orbital a).1 (A.semisimple (A.orbital a)))

private theorem ratios_rescaled (s : X.D.Γ → ℂˣ) :
    RepresentativeRatios (X.D.rescale s) (X.H.indices S X.l) X.measured.ratios.choose := by
  intro y hy hu
  obtain ⟨c, m, r, hr⟩ := X.measured.ratios.choose_spec y hy hu
  exact ⟨c, m, _, X.D.rescale_ratio s hr⟩

variable (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hζ : χ.TrivialOnBoundedOutside S) (hadm : A.admissibleΓ (A.orbital a))
    (hK : HyperspecialOutside S (K p.i)) (ha : AdelicLevels (K p.i))
    (hag : f.AgreesOver (q := q) (A.orbital a) K) (J : X.Inputs f)

include hl hp hζ hadm hK ha hag J in
set_option maxHeartbeats 1400000 in
theorem rows_of_agrees : Nonempty ((X.block hs hw I).Rows f) := by
  obtain ⟨L, g, hg, hord⟩ := J.descent
  let Y := (X.block hs hw I).data
  have hL := p.hyperspecial X.E rationalComponentRatio hl hadm hK
  have hf (v : Place F) := J.finite.rationalLabels {v}
  have ht := (X.ratios_rescaled s).transportable Y.term.d
  have hg' := hg.rescale s
  let M := hg'.ratios hp hf unipotentClass rationalUnipotentRatio X.l unipotentBounded T.arch
  let N := M.normalize hL rationalUnipotentRatio ((X.E.character_trivial_iff χ).mpr hζ)
  obtain ⟨M', hM⟩ := UnipotentIndices.Ratios.exists_constantOnOrbits Y.compatible N (fun _ => ht _)
  have hr := X.comparison hs hw I hord hg' hp hf J.elliptic hadm hK M'
  let L' := Function.update L X.l (X.E.levels (K p.i) p.g)
  have hl' : L' X.l = X.E.levels (K p.i) p.g := Function.update_self _ _ _
  have good (i : X.H.Index) : HyperspecialOutside S (L' i) := by
    by_cases he : i = X.l
    · subst i
      rwa [hl']
    · unfold L'
      rw [Function.update_of_ne he]
      exact hg.good i
  have adelic (i : X.H.Index) : AdelicLevels (L' i) := by
    by_cases he : i = X.l
    · subst i
      rw [hl']
      exact X.E.adelicLevels ha p.g
    · unfold L'
      rw [Function.update_of_ne he]
      exact hg.adelic i
  let L₀ := Y.descendantLevels hK ha L' hl' good (fun V => ⟨J.finite.representatives V⟩)
  have agree := (hag.rescale w).onBlocks I.block.install
  let B : Y.MeasuredSlice f rationalComponentRatio unipotentBounded hK := {
    L := L'
    atLift := hl'
    hyperspecial := good
    reps := L₀.reps
    M := M'
    a := g
    projection := (hg'.changeLevels hp hf L' good adelic).throughQuotient X.l
    preserves := fun N => hr.preserves_of_agrees agree p.elliptic N L₀ unipotentOutside ha hM (fun _ => ht _)
    transport := fun _ _ => ht _
    comparison := hr }
  let W := B.sliceRows (integral_of_adelicLevels (H := G) (i := p.i) ha) unipotentOutside
    rationalUnipotentRatio hζ unipotentCentralProjection unipotentClass
    ((X.C.rescale_inputs s).mpr J.elliptic)
  exact ⟨⟨W.rows, W.complete, W.raw⟩⟩

end MeasuredOrbit
end Langlands.Stabilization.Geometric.Descent
