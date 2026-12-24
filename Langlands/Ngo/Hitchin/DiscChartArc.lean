import Langlands.Ngo.Hitchin.CameralDiscChart
import Langlands.Ngo.Hitchin.DiscLaurent
import Langlands.Ngo.DeltaCodimension.DiscFrames
import Langlands.Ngo.Local.DiscArc

/-! # The invariant arc of the disc chart -/

noncomputable section
set_option autoImplicit false
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open CommRingCat (ofHom)

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Ngo.Hitchin

attribute [local instance] finite_weylGroup

namespace DiscChart

open DeltaCodimension

section Cover

variable {Y : Scheme.{u}} {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor Y Θ}
  {R : Over Y} (s₀ : ρ.F.obj (op R))
  (hR : ∀ Z : Over Y, Function.Bijective fun f : Z ⟶ R => ρ.F.map f.op s₀)

include hR in
/-- A cover representing the torsor through `s₀` carries a lift realizing any
given frame. -/
theorem exists_coverLift_eq {Z : Over Y} (s : ρ.F.obj (op Z)) :
    ∃ f₀ : Z ⟶ R, ρ.F.map f₀.op s₀ = s :=
  (hR Z).2 s

include hR in
/-- Over a complete disc with algebraically closed residue field, every morphism
from the disc lifts to a cover representing the torsor. -/
theorem exists_coverLift {K : Type u} [Field K] [IsAlgClosed K]
    (g : Spec (.of (PowerSeries K)) ⟶ Y) : Nonempty (Over.mk g ⟶ R) := by
  obtain ⟨s⟩ := DiscCover.torsorFrame g ρ
  obtain ⟨f₀, -⟩ := exists_coverLift_eq s₀ hR s
  exact ⟨f₀⟩

end Cover

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {K : Type u} [Field K]
  {t : Spec (.of K) ⟶ Spec (.of k)}
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {R : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {act : Θ →* R.Aut} {Tw : ToralTwist X.hom ρ act}
  {dl : ToralDilation k R} (E : Tw.Dilation dl) (D : LineBundle X.left)
  (a : Parameter X (E.twistedBase D) (Over.mk t)) (d : FormalDisc X t)
  (r : LineFrame D (Over.mk d.toCurve)) (s : ρ.F.obj (op (Over.mk d.toCurve)))

theorem spec_map_id : Spec.map (ofHom (PowerSeries.map (RingHom.id K))) = 𝟙 _ := by
  rw [show PowerSeries.map (RingHom.id K) = RingHom.id _ from
    RingHom.ext fun f => congrFun PowerSeries.map_id f, CommRingCat.ofHom_id, Spec.map_id]

/-- The restriction of the parameter to the disc, along the identity of its field,
is the disc point `base`. -/
theorem discPoint_id :
    discPoint d (RingHom.id K) spec_id_comp a = discMap d (RingHom.id K) ≫ base E D a d := by
  ext1
  change d.extend (RingHom.id K) spec_id_comp ≫ a.left =
    Spec.map (ofHom (PowerSeries.map (RingHom.id K))) ≫ d.map ≫ a.left
  rw [FormalDisc.extend_id, spec_map_id, Category.id_comp]

/-- Coordinates in a line frame and a torsor frame are natural in the test object. -/
theorem baseCoords_comp {Z Z' : Over X.left} (e : LineFrame D Z) (u : ρ.F.obj (op Z))
    (g : Z' ⟶ Z) (x : Z ⟶ E.twistedBase D) :
    E.baseCoords (e.restrict g) (ρ.F.map g.op u) (g ≫ x) = g ≫ E.baseCoords e u x := by
  unfold ToralTwist.Dilation.baseCoords
  rw [Equiv.trans_apply, Equiv.trans_apply, ← LineTwist.chart_natural, Equiv.symm_apply_eq,
    Tw.base.naturality, Equiv.apply_symm_apply]

/-- The split quotient coordinate of the disc chart is the invariant coordinate of
the disc point read in both frames. -/
theorem param_chart :
    Cameral.FixedChart.param s (chart E D a d r) =
      (E.baseCoords r s (base E D a d)).left ≫ pullback.fst _ _ :=
  rfl

/-- The last condition of `CameralPicardDiscs` at the disc `d`, in the frames `r`
and `s`, for the extension to the field of the disc of an invariant arc `a₀`
whose spectrum is the split quotient coordinate of the disc chart. -/
theorem discMap_extendArc [Algebra k K] (a₀ : toralInvariants k R →ₐ[k] PowerSeries K)
    (hp : Cameral.FixedChart.param s (chart E D a d r) = Spec.map (ofHom a₀.toRingHom)) :
    DiscCover.discMap (Local.extendArc a₀) ≫ Spec.map (ofHom (invariantScalarMap k K R)) =
      (E.baseCoords (r.restrict (discMap d (RingHom.id K)))
        (ρ.F.map (discMap d (RingHom.id K)).op s)
        (discPoint d (RingHom.id K) spec_id_comp a)).left ≫ pullback.fst _ _ := by
  rw [discPoint_id, baseCoords_comp, Over.comp_left, Category.assoc, ← param_chart, hp]
  change _ = Spec.map (ofHom (PowerSeries.map (RingHom.id K))) ≫ _
  rw [spec_map_id, Category.id_comp, DiscCover.discMap, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun f => Local.extendArc_apply a₀ f)

/-- The split quotient coordinate of the disc chart lies over the structure map
of the disc to the base field. -/
theorem param_chart_structure [Algebra k K] (ht : Spec.map (ofHom (algebraMap k K)) = t) :
    Cameral.FixedChart.param s (chart E D a d r) ≫
        Spec.map (ofHom (algebraMap k (toralInvariants k R))) =
      Spec.map (ofHom ((PowerSeries.C (R := K)).comp (algebraMap k K))) := by
  have hw := Over.w (((Over.mapPullbackAdj X.hom).homEquiv (Over.mk d.toCurve) _).symm
    ((Tw.base.chart s).symm (chart E D a d r)))
  have h₁ : (family X (Over.mk t)).hom ≫ X.hom = projection X (Over.mk t) ≫ t :=
    pullback.condition.symm
  refine (show Cameral.FixedChart.param s (chart E D a d r) ≫
    Spec.map (ofHom (algebraMap k (toralInvariants k R))) = _ from hw).trans ?_
  change (d.map ≫ (family X (Over.mk t)).hom) ≫ X.hom = _
  rw [Category.assoc, h₁, ← Category.assoc, d.over, ← ht, ← Spec.map_comp]
  rfl

/-- The invariant arc of the disc chart in the frames `r` and `s`: the
homomorphism of coordinate rings whose spectrum is the split quotient
coordinate of the disc point of the parameter. -/
def arc [Algebra k K] (ht : Spec.map (ofHom (algebraMap k K)) = t) :
    toralInvariants k R →ₐ[k] PowerSeries K where
  toRingHom := (Spec.preimage (Cameral.FixedChart.param s (chart E D a d r) :
    Spec (.of (PowerSeries K)) ⟶ Spec (.of (toralInvariants k R)))).hom
  commutes' c := by
    have h : CommRingCat.ofHom (algebraMap k (toralInvariants k R)) ≫
        Spec.preimage (Cameral.FixedChart.param s (chart E D a d r) :
          Spec (.of (PowerSeries K)) ⟶ Spec (.of (toralInvariants k R))) =
        CommRingCat.ofHom ((PowerSeries.C (R := K)).comp (algebraMap k K)) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage]
      exact param_chart_structure E D a d r s ht
    exact (congrArg (fun f => f.hom c) h).trans PowerSeries.algebraMap_apply.symm

theorem param_arc [Algebra k K] (ht : Spec.map (ofHom (algebraMap k K)) = t) :
    Cameral.FixedChart.param s (chart E D a d r) =
      Spec.map (ofHom (arc E D a d r s ht).toRingHom) :=
  (Spec.map_preimage _).symm

/-- The last condition of `CameralPicardDiscs` for the extension of the
invariant arc of the disc chart. -/
theorem discMap_extendArc_arc [Algebra k K] (ht : Spec.map (ofHom (algebraMap k K)) = t) :
    DiscCover.discMap (Local.extendArc (arc E D a d r s ht)) ≫
        Spec.map (ofHom (invariantScalarMap k K R)) =
      (E.baseCoords (r.restrict (discMap d (RingHom.id K)))
        (ρ.F.map (discMap d (RingHom.id K)).op s)
        (discPoint d (RingHom.id K) spec_id_comp a)).left ≫ pullback.fst _ _ :=
  discMap_extendArc E D a d r s _ (param_arc E D a d r s ht)

/-- The algebra structure on `K` given by `t` satisfies the hypothesis of `arc`. -/
theorem spec_preimage_algebra :
    letI := (Spec.preimage t).hom.toAlgebra
    Spec.map (ofHom (algebraMap k K)) = t :=
  Spec.map_preimage t

end DiscChart

end Langlands.Ngo.Hitchin
