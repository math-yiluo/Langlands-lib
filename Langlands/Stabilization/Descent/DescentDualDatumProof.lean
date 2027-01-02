import Langlands.Stabilization.Descent.DescentDualDatum
import Langlands.Stabilization.TwistedElliptic.PairTateCoroot
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsSystems
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.Endoscopy.Weighted.DiagramParameterNorm
import Langlands.Endoscopy.Data.Out

/-! # From orbit norms to equivalence of the entire endoscopic datum -/

noncomputable section

open CategoryTheory Multiplicative
open scoped Pointwise

namespace Langlands.Stabilization.Descent

open GeometricCoefficients TwistedElliptic TwistedElliptic.GeometricRoot
open Elliptic Endoscopy.Data Endoscopy.Parameter GroupScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace DescentDualDatum

section Lattice

open Endoscopy.Weighted Endoscopy.Nonstandard

variable {I A B : Type} [Fintype I] [AddCommGroup A] [AddCommGroup B]
  {P : RootDatum I A B} (d : RootOrbit.Twist P)

private def diagram : P.Aut where
  weightMap := d.θ.toLinearMap
  coweightMap := d.θ'.symm.toLinearMap
  indexEquiv := d.σ
  weight_coweight_transpose := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro x
    change P.toLinearMap (d.θ x) y = P.toLinearMap x (d.θ'.symm y)
    rw [← d.pairing_θ x (d.θ'.symm y), d.θ'.apply_symm_apply]
  root_weightMap := funext fun i => (d.root_σ i).symm
  coroot_coweightMap := by
    funext i
    change d.θ'.symm (P.coroot i) = P.coroot (d.σ.symm i)
    rw [LinearEquiv.symm_apply_eq, ← d.coroot_σ, d.σ.apply_symm_apply]
  bijective_weightMap := d.θ.bijective
  bijective_coweightMap := d.θ'.symm.bijective

private theorem coboundary [P.IsReduced] [Module.Free ℤ A] [Module.Free ℤ B]
    [Module.Finite ℤ A] [Module.Finite ℤ B] (hgen : P.corootSpan ℤ = ⊤)
    (z : Multiplicative B →* ℂˣ) (hz : ∀ i, z (ofAdd (d.Nc i)) = 1) :
    ∃ t : Multiplicative B →* ℂˣ, ∀ y : B, z (ofAdd y) =
      t (ofAdd y) / t (ofAdd (d.θ' y)) := by
  let D : BasedDatum := { I := I, X := A, Y := B, datum := P, base := d.signBase }
  have stable : (diagram d).indexEquiv '' D.simple = D.simple := by
    apply (Set.toFinite _).eq_of_subset_of_encard_le
    · exact Set.image_subset_iff.mpr fun i hi => d.signBase_stable i hi
    · exact ((diagram d).indexEquiv.injective.injOn.encard_image).symm.le
  have hθ : diagramTwist (D := D) (diagram d) = d.θ' := by
    have eq : (diagram d).coweightEquiv = d.θ'.symm := LinearEquiv.ext fun _ => rfl
    rw [diagramTwist, eq, LinearEquiv.symm_symm]
  have hn (i : D.I) : DiagramParameter.orbitSum (D := D) (diagram d) i = d.Nc i := by
    unfold DiagramParameter.orbitSum diagramNorm
    rw [hθ]
    unfold RootOrbit.Twist.Nc
    exact Finset.sum_congr rfl fun j _ => (d.coroot_pow j i).symm
  obtain ⟨α, t, hα, ht⟩ := (DiagramParameter.norm_iff (D := D) (diagram d)
    z.toAdditiveRight 0 stable).mp (fun i _ => by rw [hn]; exact congrArg Additive.ofMul (hz i))
  refine ⟨t.toMultiplicativeLeft, fun y => ?_⟩
  have h := ht y
  have hy : y ∈ CentralProjection.corootLattice D := by
    change y ∈ P.corootSpan ℤ
    rw [hgen]
    trivial
  rw [hα y hy, zero_add, AddMonoidHom.zero_apply, add_zero, hθ] at h
  exact congrArg Additive.toMul h

end Lattice

variable {F : Type} [Field F] [NumberField F] {X : Triplet F}
  {L : QuasiSplitChart F} {T : EndoscopicTorus L} {D₀ : X.Datum} {M : T.MatrixTwist X.L.n}

private theorem norms_coboundary (h : PinnedLift D₀ M)
    {s : Point T} {z : TorusDualPoints T.choice}
    (hz : ∀ y : Adelic.X T.R.Tsc, s (ofAdd y) = z (ofAdd (y ≫ geomTorusMap T.R.r)))
    (hn : Norms T s) : ∃ t : TorusDualPoints T.choice, z = t / T.dualTwist t := by
  obtain ⟨g⟩ := T.nonempty_geom
  have hsc := isSimplyConnectedFieldExtension F (AlgebraicClosure F) L.group h.sc
  have hgen := splitSimplyConnectedCorootSpan (AlgebraicClosure F) _ hsc
    (geometric T.R.T) T.geom_split _ T.geom_maximal g.J g.P g.isRootDatum g.reduced
  have hN (i : g.J) : z (ofAdd (g.twist.Nc i)) = 1 := by
    have he := g.corootSum_r (g.orbitOf i).toRoot
    rw [g.idx_orbitOf] at he
    exact (congrArg (fun y : Adelic.X T.R.T => z (ofAdd y)) he.symm).trans
      ((hz _).symm.trans (hn (g.orbitOf i)))
  obtain ⟨h₁,h₂⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite T.geom_split
  obtain ⟨h₃,h₄⟩ := T.geom_split.free_finite_cocharacterLattice
  have := g.reduced
  obtain ⟨t,ht⟩ := coboundary g.twist hgen z hN
  exact ⟨t, MonoidHom.ext fun y => ht y.toAdd⟩

private theorem trivial_center (h : PinnedLift D₀ M) : center X.L.toMatrixLGroup = ⊥ := by
  have hdual : X.L.dual = X.base.galoisL.dual := X.base.dual_eq_galois
  apply eq_bot_iff.mpr
  intro x hx
  have hx' : x ∈ X.base.galoisL.dual ∧
      x ∈ Subgroup.centralizer (X.base.galoisL.dual : Set (ComplexGL X.base.galoisL.n)) := by
    rw [← hdual]
    exact hx
  obtain ⟨_, hj, _, hr, ⟨_, J, hJ, P, hP, hred, roots⟩, _⟩ := h.torus
  have hmem : x ∈ M.j.range := by
    rw [← hr]
    exact ⟨hx'.1, Subgroup.centralizer_le hj hx'.2⟩
  obtain ⟨z, rfl⟩ := hmem
  have hsc := isSimplyConnectedFieldExtension F (AlgebraicClosure F) L.group h.sc
  have hgen := splitSimplyConnectedCorootSpan (AlgebraicClosure F) _ hsc
    (geometric T.R.T) T.geom_split _ T.geom_maximal J P hP hred
  have hker : P.corootSpan ℤ ≤ LinearMap.ker z.toAdditiveRight.toIntLinearMap := by
    apply Submodule.span_le.mpr
    intro y hy
    rw [roots] at hy
    obtain ⟨_, u, hu, _, hm, _, he⟩ := hy
    have hc := Subgroup.mem_centralizer_iff.mp hx'.2 _ (hm 1)
    have ha := he z 1
    have hc' := mul_inv_eq_iff_eq_mul.mpr hc.symm
    have ha' := hu (ha.symm.trans hc')
    change z (ofAdd y) = 1
    exact Units.ext ((mul_one _).symm.trans ha')
  have hz : z = 1 := by
    apply MonoidHom.ext
    intro y
    exact hker (hgen.ge (show y.toAdd ∈ (⊤ : Submodule ℤ _) from Submodule.mem_top))
  rw [hz, map_one]
  exact Subgroup.one_mem _

private theorem extension_and_outer (D : X.Datum) (hc : center X.L.toMatrixLGroup = ⊥)
    (hp : IsPreconnected {g | g ∈ X.L.dual ∧ D.datum.s * g = g * D.datum.s}) :
    FullExtension D ∧ Subsingleton D.datum.Out := by
  have hdual (g : ComplexGL X.L.n) :
      g ∈ D.datum.dual ↔ g ∈ X.L.dual ∧ D.datum.s * g = g * D.datum.s := by
    rw [D.datum.mem_dual_iff, hp.connectedComponentIn ⟨X.L.dual.one_mem, by simp⟩]
    rfl
  have one {z} (hz : z ∈ center X.L.toMatrixLGroup) : z = 1 := hc.le hz
  have comm (g : ComplexGL X.L.n × X.base.W) (hg : g ∈ D.datum.group) :
      D.datum.s * g.1 = g.1 * D.datum.s := by
    have he := congrArg Prod.fst (D.datum.conj g hg)
    change D.datum.s * g.1 * D.datum.s⁻¹ = D.datum.cocycle g.2 * g.1 at he
    rw [one (D.datum.isCocycle.2.1 g.2), one_mul] at he
    exact mul_inv_eq_iff_eq_mul.mp he
  constructor
  · intro g
    refine ⟨fun hg => ⟨D.datum.le hg, comm g hg⟩, ?_⟩
    rintro ⟨hg, hs⟩
    obtain ⟨c, _, h⟩ := D.datum.split
    obtain ⟨hu, hw⟩ := h g.2
    have he : (g.1 * (c g.2).1⁻¹, (1 : X.base.W)) = g * (c g.2)⁻¹ :=
      Prod.ext rfl (by simp [hw])
    rw [← D.datum.group.mul_mem_cancel_right (D.datum.group.inv_mem hu), ← he]
    apply (hdual _).mpr
    constructor
    · change (g.1 * (c g.2).1⁻¹, (1 : X.base.W)) ∈ X.L.group
      rw [he]
      exact X.L.group.mul_mem hg (X.L.group.inv_mem (D.datum.le hu))
    · exact (Commute.mul_right hs (Commute.inv_right (comm _ hu))).eq
  · have all (a : D.datum.Out) : a = 1 := by
      refine QuotientGroup.induction_on a fun b => (QuotientGroup.eq_one_iff b).mpr ?_
      apply D.datum.dual_le_outKernel
      obtain ⟨hb, _, z, hz, he⟩ := b.property
      rw [one hz, one_mul] at he
      exact (hdual _).mpr ⟨hb, (mul_inv_eq_iff_eq_mul.mp he).symm⟩
    exact ⟨fun a b => (all a).trans (all b).symm⟩

private theorem compare (D : X.Datum) (hc : center X.L.toMatrixLGroup = ⊥)
    (hp : IsPreconnected {g | g ∈ X.L.dual ∧ D₀.datum.s * g = g * D₀.datum.s})
    (hf : FullExtension D₀) {x : ComplexGL X.L.n} (hx : x ∈ X.L.dual)
    (he : x * D.datum.s * x⁻¹ = D₀.datum.s) :
    D.IsEquivalence D₀ x ∧ Subsingleton D.datum.Out := by
  let k : ComplexGL X.L.n → ComplexGL X.L.n := fun g => x⁻¹ * g * x
  have hk : Continuous k := (continuous_const.mul continuous_id).mul continuous_const
  have comm (g : ComplexGL X.L.n) :
      D.datum.s * k g = k g * D.datum.s ↔ D₀.datum.s * g = g * D₀.datum.s := by
    rw [← he, ← (MulAut.conj x).injective.eq_iff (a := D.datum.s * k g)]
    rw [map_mul _ D.datum.s (k g), map_mul _ (k g) D.datum.s,
      MulAut.conj_apply x D.datum.s, MulAut.conj_apply x (k g),
      show x * k g * x⁻¹ = g by unfold k; group]
  have mem (g : ComplexGL X.L.n) : k g ∈ X.L.dual ↔ g ∈ X.L.dual := by
    unfold k
    rw [X.L.dual.mul_mem_cancel_right hx, X.L.dual.mul_mem_cancel_left (X.L.dual.inv_mem hx)]
  have hi : k '' {g | g ∈ X.L.dual ∧ D₀.datum.s * g = g * D₀.datum.s} =
      {g | g ∈ X.L.dual ∧ D.datum.s * g = g * D.datum.s} := by
    ext y
    constructor
    · rintro ⟨g, ⟨hg, hs⟩, rfl⟩
      exact ⟨(mem g).mpr hg, (comm g).mpr hs⟩
    · have e : k (x * y * x⁻¹) = y := by unfold k; group
      rintro ⟨hy, hs⟩
      exact ⟨_, ⟨(mem _).mp (e.symm ▸ hy), (comm _).mp (e.symm ▸ hs)⟩, e⟩
  obtain ⟨hD, hout⟩ := extension_and_outer D hc (hi ▸ hp.image k hk.continuousOn)
  refine ⟨⟨hx, ?_, 1, Subgroup.one_mem _, by rw [one_mul, he]⟩, hout⟩
  have hxl : (x, (1 : X.base.W)) ∈ X.L.group := hx
  ext ⟨g, w⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv ConjAct.toConjAct,
    ConjAct.toConjAct_smul]
  simp only [MonoidHom.inl_apply, Prod.mul_def, Prod.fst_inv, Prod.snd_inv, inv_inv,
    inv_one, one_mul, mul_one]
  have hm : (k g, w) ∈ X.L.group ↔ (g, w) ∈ X.L.group := by
    have e : (k g, w) = (x, (1 : X.base.W))⁻¹ * (g, w) * (x, (1 : X.base.W)) :=
      Prod.ext rfl (by simp)
    rw [e, X.L.group.mul_mem_cancel_right hxl,
      X.L.group.mul_mem_cancel_left (X.L.group.inv_mem hxl)]
  exact (hD (k g, w)).trans ((and_congr hm (comm g)).trans (hf (g, w)).symm)

end DescentDualDatum

open DescentDualDatum

/-- Norms on the resolution determine the matrix parameter and its Weil extension. -/
theorem descentDualDatum : DescentDualDatumStatement := by
  intro F _ _ X L T D₀ M h
  have hc := trivial_center h
  have hp : IsPreconnected {g | g ∈ X.L.dual ∧ D₀.datum.s * g = g * D₀.datum.s} := by
    rw [h.pinned]
    exact h.connected
  obtain ⟨hf, hout⟩ := extension_and_outer D₀ hc hp
  refine ⟨hc, hf, hout, ?_⟩
  intro D s z x hr hn
  obtain ⟨hx, he, hz⟩ := hr
  obtain ⟨t, ht⟩ := norms_coboundary h hz hn
  have hj : M.j t ∈ X.L.dual := by
    have eq : X.L.dual = X.base.galoisL.dual := X.base.dual_eq_galois
    rw [eq]
    exact h.torus.2.1 ⟨t, rfl⟩
  refine ⟨t, ht, DescentDualDatum.compare D hc hp hf (X.L.dual.mul_mem (X.L.dual.inv_mem hj) hx) ?_⟩
  calc
    _ = (M.j t)⁻¹ * (x * D.datum.s * x⁻¹) * M.j t := by group
    _ = D₀.datum.s := by
      rw [he, ht, div_eq_mul_inv t, map_mul M.j, map_inv M.j, ← M.conjugates, h.pinned]
      group

end Langlands.Stabilization.Descent
