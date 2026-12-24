import Langlands.Stabilization.Ordinary.Spectral.UnitaryInduction
import Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

/-! Restriction of the adelic discrete recursion to a fixed diagram of levels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

open scoped Classical NNReal
open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantInduction

open AdelicDiscrete DiscreteInduction

universe w u v z a
variable {F : Type} [Field F] [NumberField F]

private def identifyTests {S T : Setting F} {D : DiscreteSystem.{w} S.G} {E : DiscreteSystem.{w} T.G}
    (h : S = T) (he : HEq D E) : Tests D →ₗ[ℂ] Tests E := by
  subst T
  cases eq_of_heq he
  exact LinearMap.id

private theorem value_identify {S T : Setting F} {D : DiscreteSystem.{w} S.G}
    {E : DiscreteSystem.{w} T.G} (h : S = T) (he : HEq D E) (t : ℝ) (x : Tests D) :
    value E t (identifyTests h he x) = value D t x := by
  subst T
  cases eq_of_heq he
  rfl

private def identifyClass {S T : Setting F} (h : S = T) : ProperClass S ↪ ProperClass T := by
  subst T
  exact Function.Embedding.refl _

private theorem iota_identify {S T : Setting F} (h : S = T) (c : ProperClass S) :
    T.iota (identifyClass h c).val = S.iota c.val := by
  subst T
  rfl

/-- An identification of the global setting and the ordinary discrete system. -/
structure AtSite (X : Site.{w,u,v} F) (Y : DiscreteInduction.Site.{w} F) : Prop where
  setting : X.S = Y.S
  system : HEq X.data Y.data

namespace AtSite

variable {X : Site.{w,u,v} F} {Y : DiscreteInduction.Site.{w} F} (H : AtSite X Y)

def lift : X.Test →ₗ[ℂ] Y.Test := (identifyTests H.setting H.system).comp (extend X.level)

theorem ordinary (t : ℝ) (x : X.Test) :
    Y.ordinary t (H.lift x) = discreteAt X.data X.level t x :=
  value_identify H.setting H.system t (extend X.level x)

def index : X.Proper ↪ ProperClass Y.S where
  toFun c := identifyClass H.setting (X.datum c)
  inj' := by
    intro c d h
    have he := (identifyClass H.setting).injective h
    exact Subtype.ext (Setting.EellOutside.toEell_injective (congrArg Subtype.val he))

theorem weight (c : X.Proper) : (Y.S.iota (H.index c).val : ℂ) = X.weight c := by
  unfold index Site.weight
  change (Y.S.iota (identifyClass H.setting (X.datum c)).val : ℂ) = _
  rw [iota_identify]
  rfl

end AtSite

namespace Diagram

variable {ι : Type z} {κ : Type a} (A : Diagram.{w,u,v,z} F ι) (D : DiscreteInduction.Diagram.{w,a} F κ)

/-- The level diagram follows the same links as the adelic one for the
classes unramified outside the specified places. -/
structure Placement where
  vertex : ι → κ
  atSite : ∀ i, AtSite (A.site i) (D.site (vertex i))
  next_eq : ∀ i c, vertex (A.next i c) = D.next (vertex i) ((atSite i).index c)
  shift_eq : ∀ i c, (D.link (vertex i) ((atSite i).index c)).shift = (A.link i c).shift

namespace Placement

variable {A D} (P : A.Placement D)

def reindex {j k : κ} (e : j = k) : (D.site j).Test →ₗ[ℂ] (D.site k).Test := by
  subst k
  exact LinearMap.id

private theorem residual_reindex {j k : κ} (e : j = k) (t : ℝ) (x : (D.site j).Test) :
    D.residual k t (reindex e x) = D.residual j t x := by
  subst k
  rfl

abbrev edge (i : ι) (c : (A.site i).Proper) := D.link (P.vertex i) ((P.atSite i).index c)

/-- Equality modulo the adelic orbital kernel, and zero transfer for all
other classes at the given level. -/
structure Compatible : Prop where
  map : ∀ i c x, (P.edge i c).valid.transferMap ((P.atSite i).lift x) =
    (P.edge i c).levels.kernel.mkQ (reindex (D := D) (P.next_eq i c)
      ((P.atSite (A.next i c)).lift ((A.link i c).representative x)))
  outside : ∀ i d, d ∉ Set.range (P.atSite i).index → ∀ x,
    (D.link (P.vertex i) d).valid.transferMap ((P.atSite i).lift x) = 0

theorem compatible_of_match
    (hm : ∀ i c x, ∃ j f g,
      ((P.edge i c).levels.source j).adelic f = (P.atSite i).lift x ∧
      ((P.edge i c).levels.target j).adelic g = reindex (D := D) (P.next_eq i c)
        ((P.atSite (A.next i c)).lift ((A.link i c).representative x)) ∧
      IsTransferAt (P.edge i c).transfer ((P.edge i c).levels.places j) f g)
    (ho : ∀ i d, d ∉ Set.range (P.atSite i).index → ∀ x,
      (D.link (P.vertex i) d).valid.transferMap ((P.atSite i).lift x) = 0) : P.Compatible := by
  refine ⟨?_, ho⟩
  intro i c x
  obtain ⟨j, f, g, hf, hg, h⟩ := hm i c x
  rw [← hf, ← hg]
  exact (P.edge i c).valid.transferMap_match (i := j) h

/-- Stability is needed only on retained classes at the shifted radii. -/
def Lower : Prop :=
  ∀ i (t : ℝ≥0) c, (P.edge i c).levels.kernel ≤ LinearMap.ker
    (D.residual (D.next (P.vertex i) ((P.atSite i).index c)) (t + (P.edge i c).shift : ℝ))

theorem lower_of_lowerNull (h : ∀ i (t : ℝ≥0), D.LowerNull (P.vertex i) t) : P.Lower :=
  fun i t c => h i t ((P.atSite i).index c)

variable {P} (H : P.Compatible) (hs : P.Lower)

include H in
theorem proper_sum (i : ι) (t : ℝ) (x : (A.site i).Test) :
    D.proper (P.vertex i) t ((P.atSite i).lift x) =
      ∑ c ∈ (A.site i).classes A.finite, (A.site i).weight c *
        D.transferred (P.vertex i) ((P.atSite i).index c) t ((P.atSite i).lift x) := by
  let f := fun d : ProperClass (D.site (P.vertex i)).S =>
    ((D.site (P.vertex i)).S.iota d.val : ℂ) *
      D.transferred (P.vertex i) d t ((P.atSite i).lift x)
  have he : HasSum f (∑ d ∈ ((A.site i).classes A.finite).map (P.atSite i).index, f d) := by
    refine hasSum_sum_of_ne_finset_zero fun d hd => ?_
    have hn : d ∉ Set.range (P.atSite i).index := by
      rintro ⟨c, rfl⟩
      exact hd (Finset.mem_map.mpr ⟨c, Site.mem_classes _ _ _, rfl⟩)
    have hz := (D.link (P.vertex i) d).valid.representative_zero (H.outside i d hn x)
    change _ * D.residual _ _ ((D.link (P.vertex i) d).valid.representative _) = 0
    rw [hz, map_zero, mul_zero]
  rw [(D.proper_hasSum (P.vertex i) t ((P.atSite i).lift x)).unique he, Finset.sum_map]
  exact Finset.sum_congr rfl fun c _ => by simp only [f, AtSite.weight]

include H hs in
theorem transferred_eq (i : ι) (t : ℝ≥0) (x : (A.site i).Test) (c : (A.site i).Proper) :
    D.transferred (P.vertex i) ((P.atSite i).index c) t ((P.atSite i).lift x) =
      D.residual (P.vertex (A.next i c)) (t + (A.link i c).shift : ℝ)
        ((P.atSite (A.next i c)).lift ((A.link i c).representative x)) := by
  have he := congrArg ((P.edge i c).levels.kernel.liftQ _ (hs i t c))
    (((P.edge i c).valid.project_representative _).trans (H.map i c x))
  refine he.trans ?_
  change D.residual _ (t + (D.link (P.vertex i) ((P.atSite i).index c)).shift : ℝ)
    (reindex (D := D) (P.next_eq i c) _) = _
  rw [P.shift_eq, residual_reindex]

include H hs in
theorem residual_eq (h : A.Estimates) (i : ι) (t : ℝ≥0) (x : (A.site i).Test) :
    D.residual (P.vertex i) t ((P.atSite i).lift x) = (A.discreteSeries h).residual i t x := by
  induction i using (measure A.rank).wf.induction generalizing t with
  | h i ih =>
    rw [D.residual_eq, Series.residual_eq, LinearMap.sub_apply, LinearMap.sub_apply,
      AtSite.ordinary, proper_sum H, Series.proper_apply]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [transferred_eq H hs]
    exact congrArg ((A.site i).weight c * ·) (ih (A.next i c) (A.decrease i c)
      (t + (A.link i c).shift) ((A.link i c).representative x))

include H hs in
theorem endoscopic_eq (h : A.Estimates) (i : ι) (t : ℝ≥0) (x : (A.site i).Test) :
    D.endoscopic (P.vertex i) t ((P.atSite i).lift x) = (A.discreteSeries h).endoscopic i t x := by
  have hq : (D.site (P.vertex i)).S.G.toMultipleGroup.IsQuasiSplit ↔
      (A.site i).S.G.toMultipleGroup.IsQuasiSplit := by rw [(P.atSite i).setting]
  by_cases hq' : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · rw [D.endoscopic_quasi _ (hq.mpr hq'), Series.endoscopic_quasi _ _ hq', AtSite.ordinary]
    rfl
  · rw [D.endoscopic_other _ (mt hq.mp hq'), Series.endoscopic_other _ _ hq',
      proper_sum H, Series.proper_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [transferred_eq H hs]
    exact congrArg ((A.site i).weight c * ·) (residual_eq H hs h (A.next i c)
      (t + (A.link i c).shift) ((A.link i c).representative x))

include H hs in
theorem induced_iff (U : A.Tuples) (h : A.Estimates) (i : ι) (t : ℝ≥0) (x : (A.site i).Test)
    (htr : (U i t).TraceAt x) (e s : ℂ) :
    ((A.unitarySeries U).endoscopic i t x - D.endoscopic (P.vertex i) t ((P.atSite i).lift x) = e ∧
      ∀ hq, (A.unitarySeries U).stable i hq t x -
        D.stable (P.vertex i) (by rw [← (P.atSite i).setting]; exact hq) t ((P.atSite i).lift x) = s) ↔
    (((A.unitarySeries U).difference (A.discreteSeries h)).proper i t x =
      e - (if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then s else 0) ∧
      ((A.site i).S.G.toMultipleGroup.IsQuasiSplit → (U i t).induced x = e)) := by
  simp only [endoscopic_eq H hs h, DiscreteInduction.Diagram.stable, residual_eq H hs h]
  exact A.induced_iff U h i t x htr e s

end Placement
end Diagram
end Langlands.Stabilization.Ordinary.Spectral.InvariantInduction
