import Langlands.Endoscopy.TwistedTransferFactor.ZPairPinning
import Langlands.Endoscopy.TwistedTransferFactor.ZPairFullRank
import Langlands.Stabilization.Elliptic.OpenKernel
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Geometric splitting for the ordinary global matrix z-pair lemma -/

noncomputable section
open Topology Multiplicative

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Stabilization.StandardModel.MatrixClosure
open Langlands.Endoscopy.Global Generic Parameter CentreLattice ZPair

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] pointsTopology

/-- The diagonal formula gives continuity. The open mapping theorem applied to
  the closed image then gives the subspace topology. -/
private theorem torusEmbedding {n : ℕ} {N : Type} [AddCommGroup N] [Module.Finite ℤ N]
    (j : Points N →* ComplexGL n) (hi : Function.Injective j)
    (p : ComplexGL n) (w : Fin n → N)
    (hp : ∀ z, (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hc : IsClosed (j.range : Set (ComplexGL n))) : IsEmbedding j := by
  have hj : Continuous j := by
    have he : ⇑j = fun z => p⁻¹ * diagUnit (fun i => z (ofAdd (w i))) * p := by
      funext z
      have h : p * j z * p⁻¹ = diagUnit (fun i => z (ofAdd (w i))) := Units.ext (hp z)
      rw [← h]
      group
    rw [he]
    refine (continuous_const.mul (continuous_diagUnit.comp ?_)).mul continuous_const
    apply continuous_pi
    intro i
    exact (continuous_apply (w i)).comp (show Continuous
      (fun (z : Points N) y => z (ofAdd y)) from continuous_induced_dom)
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  let : LocallyCompactSpace (ComplexGL n) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  let : LocallyCompactSpace j.range := hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let := points_group N
  let := (points_compactness N).2
  have h : Continuous j.rangeRestrict := hj.subtype_mk _
  have ho : IsOpenMap j.rangeRestrict :=
    MonoidHom.isOpenMap_of_sigmaCompact j.rangeRestrict j.rangeRestrict_surjective h
  have hi' : Function.Injective j.rangeRestrict := MonoidHom.rangeRestrict_injective_iff.mpr hi
  exact IsEmbedding.subtypeVal.comp
    (IsOpenEmbedding.of_continuous_injective_isOpenMap h hi' ho).isEmbedding

private theorem openMatrixKernel {F : Type} [Field F] {n : ℕ}
    (r : Field.absoluteGaloisGroup F →* ComplexGL n) (hr : Continuous r) :
    IsOpen (r.ker : Set (Field.absoluteGaloisGroup F)) := by
  obtain ⟨U, hU, hu⟩ := exists_openSubgroup_le_ker (galois_hasSmallOpenSubgroups F) r hr
  exact Subgroup.isOpen_mono hu hU

/-- The common finite Galois quotient of the two sections supplies all the
  splitting conditions, including the quotient topology on the pinning subgroup. -/
theorem zPairGlobalSplitting : ZPairGlobalSplittingStatement := by
  intro F _ _ S D R z _ L M s hs d hd hgal hlift hold
  obtain ⟨r, hr, hrL⟩ := S.dualModel.section_exists
  let K : Subgroup (Field.absoluteGaloisGroup F) := r.ker ⊓ s.ker
  have ho : IsOpen (K : Set (Field.absoluteGaloisGroup F)) :=
    (openMatrixKernel r hr).inter (openMatrixKernel s hs.1)
  let Γ := Field.absoluteGaloisGroup F ⧸ K
  let : CompactSpace (Field.absoluteGaloisGroup F) :=
    inferInstanceAs (CompactSpace (Gal(AlgebraicClosure F/F)))
  let : DiscreteTopology Γ := QuotientGroup.discreteTopology ho
  let : Finite Γ := K.quotient_finite_of_isOpen ho
  let π : Field.absoluteGaloisGroup F →ₜ* Γ := ⟨QuotientGroup.mk' K, QuotientGroup.continuous_mk⟩
  let σ := π.toMonoidHom.comp S.projection.toMonoidHom
  have hσc : Continuous σ := π.continuous.comp S.projection.continuous
  have hσ : Function.Surjective σ := by
    intro γ
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective K γ
    exact S.dense.exists_mem_open ((isOpen_discrete {γ}).preimage π.continuous) ⟨a, ha⟩
  have hK (w) (hw : σ w = 1) : S.projection w ∈ K :=
    (QuotientGroup.eq_one_iff (N := K) (S.projection w)).mp hw
  have hsplit (w) (hw : σ w = 1) : ((1 : ComplexGL S.L.n), w) ∈ S.L.group := by
    have h : r (S.projection w) = 1 := (hK w hw).1
    change ((1 : ComplexGL S.galoisL.n), S.projection w) ∈ S.galoisL.group
    rw [← h]
    exact hrL _
  have hsec (w) (hw : σ w = 1) : (d.s w).val.1 = 1 := by
    rw [hd w]
    exact (hK w hw).2
  obtain ⟨act, hcont, heq, halg⟩ := centreAction d S.projection.toMonoidHom hgal hσ hsec
  let b := chosenChoice F R.group.G z.isZExtension.target_reductive
  let N := b.lattice (AlgebraicClosure F)
  let : Module.Free ℤ N := (Realization.choice_lattice_free_finite b).1
  let : Module.Finite ℤ N := (Realization.choice_lattice_free_finite b).2
  let j : Points N →* ComplexGL S.L.n := R.dualModel.embed b
  obtain ⟨hi, hj, ⟨p, w, hp⟩, hcent, -, -⟩ := R.dualModel.isDual b
  have hle : j.range ≤ D.datum.dual := R.dual_eq ▸ hj
  have hclosed : IsClosed (j.range : Set (ComplexGL S.L.n)) := by
    have hc : IsClosed (R.galoisL.dual : Set (ComplexGL S.L.n)) :=
      R.dualModel.closed.preimage (continuous_id.prodMk (continuous_const (y := 1)))
    change IsClosed ((R.dualModel.embed b).range : Set (ComplexGL S.L.n))
    rw [← hcent]
    exact hc.inter (Set.isClosed_centralizer (j.range : Set (ComplexGL S.L.n)))
  have hcentral (g : ComplexGL S.L.n) (hg : g ∈ S.dual) (h : ∀ x, g * j x = j x * g) :
      g ∈ j.range := by
    apply (fullRank R b).le
    refine ⟨hg, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (h x).symm
  let T : SplittingTorus d (pinningSubgroup d) σ N := {
    torus := j
    embedding := torusEmbedding j hi p w hp hclosed
    le_dual := hj.trans R.dual_le
    centralizer := hcentral
    restrict := b.projection (AlgebraicClosure F)
    surjective := (b.corootImage (AlgebraicClosure F)).mkQ_surjective
    old_eq := MonoidHom.ext fun χ => (hold χ).symm
    split := hsplit
    trivial := fun x hx y => pinningCommutes d x (hsec _ hx) (hle ⟨y, rfl⟩) }
  have hsur : Function.Surjective (fun x : pinningSubgroup d => source D.datum x) := by
    intro v
    obtain ⟨x, hx, h⟩ := hlift v
    refine ⟨⟨x, ?_⟩, hx⟩
    intro a c e
    rw [hx]
    exact h a c e
  exact ⟨{
    P := pinningSubgroup d
    quotient := pinningQuotient d T hle hσc hsec hsur
    pinning := pinningSubgroup_preserves d
    Γ := Γ
    σ := σ
    continuous := hσc
    surjective := hσ
    factor := ⟨π, rfl⟩
    action := act
    continuousAction := hcont
    equivariant := heq
    algebraic := halg
    N := N
    torus := T }⟩

end Langlands.Endoscopy.TwistedTransferFactor
