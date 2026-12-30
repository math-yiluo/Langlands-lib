import Langlands.Endoscopy.Global.ZDualProjection
import Langlands.Endoscopy.TwistedTransferFactor.ZParameterProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupComparisonProof
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.Torus.CentralRigidityReduction
import Langlands.GroupScheme.Torus.MaximalSelfCentralizingDescent
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # Extending the dual projection by the splitting section -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.TwistedTransferFactor
open Langlands.Endoscopy.TransferFactor (dualAct cocharacterMap)
open ZPair CentreLattice

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global.Realization

attribute [local instance] pointsTopology

namespace ZDualProjection

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
  {G : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension G}

local notation "E" => AlgebraicClosure F
local notation "B" => CommGroupScheme.baseChange (algebraBaseMap F E)
local notation "A" => GroupScheme.baseChange (algebraBaseMap F E)
local notation "q" => S.projection.toMonoidHom
local notation "Z₀" => chosenChoice F z.Z.toGrp
  z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting
local notation "a₀" => chosenChoice F z.H z.isZExtension.source_reductive

/-- Evaluate a character of `π₁(Z)` on the actual cocharacters of `Z`. -/
private def index (z : ZExtension G) : DualLattice F z.Z →ₗ[ℤ] Central E z :=
  let c := chosenChoice F z.Z.toGrp
    z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting
  letI := c.isMaximal.isIso_of_torus z.isZExtension.induced.isTorus
  let j : z.Z ⟶ c.torus := Additive.ofMul (inv c.inclusion)
  (c.projection E).comp (cocharacterMap F E j).toIntLinearMap

omit [NumberField F] in
private theorem index_galois (σ : Field.absoluteGaloisGroup F) (ν : DualLattice F z.Z) :
    centralAction E z σ (index z ν) = index z (dualGalois F z.Z σ ν) := by
  let := (Z₀).isMaximal.isIso_of_torus z.isZExtension.induced.isTorus
  let j : z.Z ⟶ (Z₀).torus := Additive.ofMul (inv (Z₀).inclusion)
  exact congrArg ((Z₀).projection E)
    (cocharacterLattice.galoisRepresentation_postcompose F E j σ ν)

private theorem index_factor (a : Choice F z.H) (k : z.Z ⟶ a.torus)
    (hk : CommGroupScheme.groupHom k ≫ a.inclusion = z.i) (ν : DualLattice F z.Z) :
    inclusion E z (index z ν) = a.comparison E a₀
      (a.projection E (cocharacterMap F E k ν)) := by
  let := (Z₀).isMaximal.isIso_of_torus z.isZExtension.induced.isTorus
  let j : z.Z ⟶ (Z₀).torus := Additive.ofMul (inv (Z₀).inclusion)
  let u : (Z₀).torus ⟶ z.Z := Additive.ofMul (Z₀).inclusion
  have hu : j ≫ u = 𝟙 _ := Additive.toMul.injective (IsIso.inv_hom_id (Z₀).inclusion)
  have hfac : (Z₀).IsTorusFactorization E a z.i ((B).map (u ≫ k)) := by
    change (A).map (Z₀).inclusion ≫ (A).map z.i =
      (A).map ((Z₀).inclusion ≫ CommGroupScheme.groupHom k) ≫ (A).map a.inclusion
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hk]
  have hm := (algebraicFundamentalGroupMap F E z.Z.toGrp z.H
    z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting
    z.isZExtension.source_reductive Z₀ a₀ z.i).2.1.2 a _ hfac (ν ≫ (B).map j)
  rw [Category.assoc, ← Functor.map_comp, ← Category.assoc j, hu, Category.id_comp] at hm
  exact hm

section Projection

variable {J : MatrixLGroup S.W} (d : DualRealization D.datum (AlgebraicClosure F) z J)

private def component (x : J.group) : (target J).ker :=
  ⟨x * (d.s (target J x))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, d.s_over, mul_inv_cancel]⟩

private theorem component_ker (y : (target J).ker) : component d y.val = y := by
  apply Subtype.ext
  change y.val * (d.s (target J y.val))⁻¹ = y.val
  rw [show target J y.val = 1 from y.property, map_one, inv_one, mul_one]

private theorem component_section (w : S.W) : component d (d.s w) = 1 := by
  apply Subtype.ext
  change d.s w * (d.s (target J (d.s w)))⁻¹ = 1
  rw [d.s_over, mul_inv_cancel]

private theorem project_component_mul (hp : IsProjection d (project d))
    (hg : RespectsGalois d q)
    (hx : ∀ w, ∃ x : D.datum.group, source D.datum x = w ∧
      ∀ h k : (source D.datum).ker, x * h.val = k.val * x →
        d.s w * d.i h = d.i k * d.s w)
    (x y : J.group) :
    project d (component d (x * y)) = project d (component d x) *
      dualAct q (centralAction E z) (target J x) (project d (component d y)) := by
  obtain ⟨t, h, he⟩ := d.generate (component d y)
  obtain ⟨u, _, hu⟩ := hx (target J x)
  let k : (source D.datum).ker := ⟨u * h.val * u⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv,
      show source D.datum h.val = 1 from h.property, mul_one, mul_inv_cancel]⟩
  have hk := hu h k (by
    change u * h.val = u * h.val * u⁻¹ * u
    rw [inv_mul_cancel_right])
  let t' := dualAct q (newAction E z) (target J x) t
  have e : ((component d x)⁻¹ * component d (x * y)).val = d.new t' * d.i k := by
    calc
      _ = d.s (target J x) * (component d y).val * (d.s (target J x))⁻¹ := by
        change (x * (d.s (target J x))⁻¹)⁻¹ * (x * y * (d.s (target J (x * y)))⁻¹) =
          d.s (target J x) * (y * (d.s (target J y))⁻¹) * _
        rw [map_mul, map_mul]
        group
      _ = _ := by
        rw [he, ← mul_assoc, hg, mul_assoc (d.new _), hk, ← mul_assoc (d.new _),
          mul_inv_cancel_right]
  have h' := hp _ t' k e
  rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at h'
  rw [h', hp _ t h he, ← pull_dualAct]

private def value (x : J.group) : DualTorus F z.Z :=
  pull (index z) (project d (component d x))

private theorem value_continuous (hc : Continuous (project d)) (ν : DualLattice F z.Z) :
    Continuous fun x => (value d x (ofAdd ν) : ℂ) := by
  have ht : Continuous (target J) := continuous_snd.comp continuous_subtype_val
  have hcomp : Continuous (component d) :=
    (continuous_id.mul (d.s_continuous.comp ht).inv).subtype_mk _
  have hev : Continuous (fun (χ : Points (Central E z)) y => χ (ofAdd y)) :=
    continuous_induced_dom
  exact Units.continuous_val.comp ((continuous_apply (index z ν)).comp
    (hev.comp (hc.comp hcomp)))

private theorem value_cocycle (hp : IsProjection d (project d))
    (hg : RespectsGalois d q)
    (hx : ∀ w, ∃ x : D.datum.group, source D.datum x = w ∧
      ∀ h k : (source D.datum).ker, x * h.val = k.val * x →
        d.s w * d.i h = d.i k * d.s w)
    (x y : J.group) :
    value d (x * y) = value d x * dualAct q (dualGalois F z.Z) (target J x) (value d y) := by
  unfold value
  rw [project_component_mul d hp hg hx, map_mul]
  apply congrArg (pull (index z) (project d (component d x)) * ·)
  refine MonoidHom.ext fun ν => ?_
  exact congrArg (fun u => project d (component d y) (ofAdd u))
    (index_galois (z := z) (q (target J x))⁻¹ ν.toAdd)

private theorem value_section (w : S.W) : value d (d.s w) = 1 := by
  rw [value, component_section, map_one, map_one]

private theorem value_old (hp : IsProjection d (project d)) (h : (source D.datum).ker) :
    value d (d.i h) = 1 := by
  let y : (target J).ker := ⟨d.i h, d.i_over h⟩
  change value d y.val = 1
  rw [value, component_ker, hp y 1 h (by rw [map_one, one_mul]), map_one, map_one]

end Projection

section Tori

variable {L : MatrixLGroup (Field.absoluteGaloisGroup F)}
local notation "J₁" => L.weilPullback q

private theorem in_pullback {g : ComplexGL L.n} (hg : g ∈ L.dual) :
    (g, (1 : S.W)) ∈ (J₁).group := by
  change g ∈ (J₁).dual
  rw [dual_weilPullback]
  exact hg

/-- In the torus of any choice, the coordinates of the new centre are obtained
by the canonical comparison to the chosen presentation of the fundamental group. -/
private theorem new_matrix (M : DualModel F z.H L)
    (d : DualRealization D.datum E z J₁)
    (hnew : ∀ χ, (d.new χ).val.1 = M.embed a₀
      (χ.comp ((a₀).projection E).toAddMonoidHom.toMultiplicative))
    (a : Choice F z.H) (χ : Points (New E z)) :
    (d.new χ).val.1 = M.embed a
      (pull ((a.comparison E a₀).comp (a.projection E)) χ) := by
  obtain ⟨g, e, he, hc⟩ := ((algebraicFundamentalGroupComparison F E z.H
    z.isZExtension.source_reductive).1 a a₀).2.1
  obtain ⟨x, hx, hxe⟩ := (M.compare a a₀ e).mp ⟨g, he⟩
  let y : (target J₁).ker := ⟨⟨(x, 1), in_pullback (S := S) (L := L) hx⟩, rfl⟩
  have hv : d.new χ ∈ (Subgroup.center (target J₁).ker).map (target J₁).ker.subtype :=
    d.new_range ▸ (show d.new χ ∈ d.new.range from ⟨χ, rfl⟩)
  obtain ⟨u, hu, hχ⟩ := hv
  change u.val = d.new χ at hχ
  have hcomm : x * (d.new χ).val.1 = (d.new χ).val.1 * x := by
    rw [← hχ]
    exact congrArg (fun t : (target J₁).ker => t.val.val.1) (Subgroup.mem_center_iff.mp hu y)
  calc
    _ = x * (d.new χ).val.1 * x⁻¹ := by rw [hcomm, mul_inv_cancel_right]
    _ = _ := by
      rw [hnew, hxe]
      apply congrArg (M.embed a)
      refine MonoidHom.ext fun ν => ?_
      exact congrArg (fun m => χ (ofAdd m)) (hc ν.toAdd).symm

omit [NumberField F] in
/-- The factorization of the central torus in a maximal torus is preserved by
geometric conjugation, because the embedding of the central torus is fixed. -/
private theorem compare_factor (a b : Choice F z.H)
    (k : z.Z ⟶ a.torus) (hk : CommGroupScheme.groupHom k ≫ a.inclusion = z.i)
    (l : z.Z ⟶ b.torus) (hl : CommGroupScheme.groupHom l ≫ b.inclusion = z.i)
    {g : rationalPoints ((A).obj z.H)} {e : (B).obj a.torus ≅ (B).obj b.torus}
    (he : a.IsConjugationComparison E b g e) : (B).map k ≫ e.hom = (B).map l := by
  have hmono : Mono ((A).map b.inclusion).hom.hom.left :=
    (b.geometric_isMaximalTorus E).2.1.mono
  have hmono' : Mono ((A).map b.inclusion).hom.hom := Over.mono_of_mono_left _
  have h : CommGroupScheme.groupHom ((B).map k ≫ e.hom) ≫ (A).map b.inclusion =
      CommGroupScheme.groupHom ((B).map l) ≫ (A).map b.inclusion := by
    change ((A).map (CommGroupScheme.groupHom k) ≫ CommGroupScheme.groupHom e.hom) ≫
        (A).map b.inclusion = (A).map (CommGroupScheme.groupHom l) ≫ (A).map b.inclusion
    unfold Choice.IsConjugationComparison at he
    rw [Category.assoc, ← he, ← Category.assoc, ← Functor.map_comp, hk, ← Functor.map_comp,
      hl, (z.isZExtension.central.baseChange (algebraBaseMap F E)).comp_innerIso_hom g]
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply (cancel_mono ((A).map b.inclusion).hom.hom).mp
  exact congrArg (fun f => f.hom.hom) h

omit [NumberField F] in
private theorem kernel_zero (a : Choice F z.H) (b : Choice F G)
    (r : a.torus ⟶ b.torus) (hr : CommGroupScheme.groupHom r ≫ b.inclusion = a.inclusion ≫ z.p)
    (k : z.Z ⟶ a.torus) (hk : CommGroupScheme.groupHom k ≫ a.inclusion = z.i) : k ≫ r = 0 := by
  have hi : z.i.hom.hom ≫ z.p.hom.hom = 1 := by
    apply (mem_range_kernelι_iff z.p _).mp
    rw [z.isZExtension.quotient.2.2.2]
    exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
  have hmono : Mono b.inclusion.hom.hom.left := b.isMaximal.2.1.mono
  have hmono' : Mono b.inclusion.hom.hom := Over.mono_of_mono_left _
  have h : CommGroupScheme.groupHom (k ≫ r) ≫ b.inclusion = z.i ≫ z.p := by
    change (CommGroupScheme.groupHom k ≫ CommGroupScheme.groupHom r) ≫ b.inclusion = _
    rw [Category.assoc, hr, ← Category.assoc, hk]
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply (cancel_mono b.inclusion.hom.hom).mp
  change (CommGroupScheme.groupHom (k ≫ r)).hom.hom ≫ b.inclusion.hom.hom =
    (1 : _ ⟶ _) ≫ b.inclusion.hom.hom
  rw [← Grp.comp_hom_hom, h, Grp.comp_hom_hom, hi, MonObj.one_comp]

end Tori

section Compatible

variable {R : Realization D} {z' : ZExtension R.group.G}
  {L : MatrixLGroup (Field.absoluteGaloisGroup F)}
local notation "J₁" => L.weilPullback q
local notation "c₀" => chosenChoice F z'.H z'.isZExtension.source_reductive

variable (M : DualModel F z'.H L) (d : DualRealization D.datum (AlgebraicClosure F) z'
    (L.weilPullback S.projection.toMonoidHom))
  (a : Choice F z'.H) (b : Choice F R.group.G) (r : a.torus ⟶ b.torus)
  (hr : CommGroupScheme.groupHom r ≫ b.inclusion = a.inclusion ≫ z'.p)
  (hi : ∀ (x : TorusDualPoints b) (hx : (R.dualModel.embed b x, (1 : S.W)) ∈ D.datum.group),
    (d.i ⟨⟨_, hx⟩, rfl⟩).val.1 = M.embed a (dualPullback a b
      ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r) x))
  (hnew : let c := chosenChoice F z'.H z'.isZExtension.source_reductive
          ∀ χ, (d.new χ).val.1 = M.embed c
            (χ.comp (c.projection (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative))
  (hp : IsProjection d (project d))

include hi in
/-- If an element of the included old dual group lies in the compatible dual
torus, then its preimage centralizes the old torus and thus belongs to it. -/
private theorem old_in_torus (h : (source D.datum).ker)
    (t : TorusDualPoints a) (ht : (d.i h).val.1 = M.embed a t) :
    ∃ x : TorusDualPoints b, t = dualPullback a b ((B).map r) x := by
  have hm : ∀ x : TorusDualPoints b, (R.dualModel.embed b x, (1 : S.W)) ∈ D.datum.group := by
    intro x
    have hx := (R.dualModel.isDual b).2.1 (show R.dualModel.embed b x ∈
      (R.dualModel.embed b).range from ⟨x, rfl⟩)
    rw [R.dual_eq] at hx
    exact hx
  have h1 : h.val.val.2 = 1 := h.property
  have hd : h.val.val.1 ∈ R.galoisL.dual := by
    rw [R.dual_eq]
    change (h.val.val.1, (1 : S.W)) ∈ D.datum.group
    rw [← h1]
    exact h.val.property
  have hmem : h.val.val.1 ∈ (R.dualModel.embed b).range := by
    apply (R.dualModel.isDual b).2.2.2.1.le
    refine Subgroup.mem_inf.mpr ⟨hd, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro g hg
    obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hg
    let u : (source D.datum).ker := ⟨⟨_, hm x⟩, rfl⟩
    have hc : u * h = h * u := by
      apply d.i_closed.injective
      rw [map_mul, map_mul]
      apply Subtype.ext
      apply Prod.ext
      · change (d.i u).val.1 * (d.i h).val.1 = (d.i h).val.1 * (d.i u).val.1
        have hu : (d.i u).val.1 = _ := hi x (hm x)
        rw [hu, ht, ← map_mul, ← map_mul]
        exact congrArg (M.embed a) (mul_comm (dualPullback a b ((B).map r) x) t)
      · change target J₁ (d.i u) * target J₁ (d.i h) = target J₁ (d.i h) * target J₁ (d.i u)
        rw [d.i_over, d.i_over]
    exact congrArg (fun v : (source D.datum).ker => v.val.val.1) hc
  obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp hmem
  have hh : h = ⟨⟨_, hm x⟩, rfl⟩ := Subtype.ext (Subtype.ext (Prod.ext hx.symm h1))
  refine ⟨x, (M.isDual a).1 ?_⟩
  rw [← ht, hh]
  exact hi x (hm x)

include hi hr hnew hp in
private theorem value_compatible (k : z'.Z ⟶ a.torus)
    (hk : CommGroupScheme.groupHom k ≫ a.inclusion = z'.i)
    (t : TorusDualPoints a) (ht : (M.embed a t, (1 : S.W)) ∈ (J₁).group) :
    value d ⟨_, ht⟩ = t.comp (cocharacterMap F E k).toMultiplicative := by
  let y : (target J₁).ker := ⟨⟨_, ht⟩, rfl⟩
  obtain ⟨χ, h, he⟩ := d.generate y
  let u : TorusDualPoints a := pull ((a.comparison E c₀).comp (a.projection E)) χ
  have hχ : (d.new χ).val.1 = M.embed a u := new_matrix M d hnew a χ
  have hmat : M.embed a t = (d.new χ).val.1 * (d.i h).val.1 :=
    congrArg (fun x : (J₁).group => x.val.1) he
  have ht' : (d.i h).val.1 = M.embed a (u⁻¹ * t) := by
    rw [map_mul, map_inv (M.embed a) u, ← hχ, hmat]
    exact (inv_mul_cancel_left _ _).symm
  obtain ⟨x, hx⟩ := old_in_torus M d a b r hi h (u⁻¹ * t) ht'
  have htx : t = u * dualPullback a b ((B).map r) x := by
    apply (M.isDual a).1
    rw [map_mul, ← hχ, ← hx, ← ht']
    exact hmat
  have hkr := kernel_zero a b r hr k hk
  have hzero : (B).map (k ≫ r) = 0 := by
    rw [hkr]
    apply Additive.toMul.injective
    exact CentralRigidity.baseChange_map_zero (H := z'.Z.toGrp) (G := b.torus.toGrp)
      (algebraBaseMap F E)
  change pull (index z') (project d (component d y.val)) = _
  rw [component_ker, hp _ χ h he, htx]
  refine MonoidHom.ext fun ν => ?_
  change χ (ofAdd (inclusion E z' (index z' ν.toAdd))) =
    u (ofAdd (cocharacterMap F E k ν.toAdd)) *
    x (ofAdd ((ν.toAdd ≫ (B).map k) ≫ (B).map r))
  rw [index_factor a k hk, Category.assoc, ← Functor.map_comp, hzero,
    Limits.comp_zero, ofAdd_zero, map_one, mul_one]
  rfl

include hi hr hnew hp in
private theorem value_torus (a' : Choice F z'.H) (k' : z'.Z ⟶ a'.torus)
    (hk' : CommGroupScheme.groupHom k' ≫ a'.inclusion = z'.i)
    (t : TorusDualPoints a') (ht : (M.embed a' t, (1 : S.W)) ∈ (J₁).group) :
    value d ⟨_, ht⟩ = t.comp (cocharacterMap F E k').toMultiplicative := by
  have hH := z'.isZExtension.source_reductive
  have := hH.smooth
  have := hH.isAffineHom
  obtain ⟨k, hk⟩ : ∃ k : z'.Z ⟶ a.torus, CommGroupScheme.groupHom k ≫ a.inclusion = z'.i :=
    ⟨Additive.ofMul _, relativeMaximalTorusCentralFactor_comp hH.isReductive
      a.isMaximal.1.relativeTorus a.inclusion a.isMaximal.2.1 a.isMaximal.isFibrewiseMaximalTorus
      z'.i z'.isZExtension.central⟩
  obtain ⟨g, e, he, _⟩ := ((algebraicFundamentalGroupComparison F E z'.H hH).1 a a').2.1
  obtain ⟨x, hx, hxe⟩ := (M.compare a a' e).mp ⟨g, he⟩
  let u := dualPullback a a' e.hom t
  have hu : (M.embed a u, (1 : S.W)) ∈ (J₁).group :=
    in_pullback (S := S) (L := L) ((M.isDual a).2.1 ⟨u, rfl⟩)
  let v : (target J₁).ker := ⟨⟨(x, 1), in_pullback (S := S) (L := L) hx⟩, rfl⟩
  let y : (target J₁).ker := ⟨⟨_, ht⟩, rfl⟩
  let y' : (target J₁).ker := ⟨⟨_, hu⟩, rfl⟩
  have hy : v * y * v⁻¹ = y' := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact hxe t
    · change (1 : S.W) * 1 * 1⁻¹ = 1
      simp
  have hv : value d y'.val = value d y.val := by
    unfold value
    rw [component_ker, component_ker, ← hy, map_mul (project d), map_mul (project d),
      map_inv (project d),
      mul_comm (project d v)]
    exact congrArg (pull (index z')) (mul_inv_cancel_right (project d y) (project d v))
  have hk'' := compare_factor a a' k hk k' hk' he
  change value d y.val = _
  rw [← hv]
  refine (value_compatible M d a b r hr hi hnew hp k hk u hu).trans ?_
  refine MonoidHom.ext fun ν => ?_
  change t (ofAdd ((ν.toAdd ≫ (B).map k) ≫ e.hom)) = t (ofAdd (ν.toAdd ≫ (B).map k'))
  rw [Category.assoc, hk'']

end Compatible

end ZDualProjection

open ZDualProjection in
/-- Extension of the projection to the dual kernel torus by the specified splitting. -/
theorem zDualProjection : ZDualProjectionStatement := by
  intro F _ _ S D R z L M d s hs hsec hg htorus hnew hx
  let J := L.weilPullback S.projection.toMonoidHom
  have hc : IsClosed (J.dual : Set (ComplexGL J.n)) := by
    change IsClosed ((L.weilPullback S.projection.toMonoidHom).dual : Set (ComplexGL L.n))
    rw [dual_weilPullback]
    exact M.closed.preimage (continuous_id.prodMk continuous_const :
      Continuous (fun x : ComplexGL L.n => (x, (1 : Field.absoluteGaloisGroup F))))
  obtain ⟨hp, _, _, hq, _⟩ := zProjection D.datum F (AlgebraicClosure F) R.group.G z J d hc
  obtain ⟨a, b, r, hr, hi⟩ := htorus
  let P : CentralDualProjection S.projection.toMonoidHom M z.i :=
    { map := value d
      cocycle := value_cocycle d hp hg hx
      continuous := value_continuous d hq.continuous
      torus := value_torus M d a b r hr hi hnew hp
      natural := ⟨s, hs, fun w hw => by
        have he : (⟨_, hw⟩ : J.group) = d.s w := Subtype.ext (hsec w).symm
        rw [he]
        exact value_section d w⟩ }
  exact ⟨P, value_section d, value_old d hp⟩

end Langlands.Endoscopy.Global.Realization
