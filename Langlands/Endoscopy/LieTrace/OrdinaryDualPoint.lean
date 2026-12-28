import Langlands.Endoscopy.LieTrace.OrdinaryRowParameter
import Langlands.Endoscopy.TransferFactor.ADataChangeRoots

/-! # The ordinary endoscopic element on the common dual torus -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open LocalDuality Data Parameter Generic TransferFactor Weighted Nonstandard
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  (C : OrdinaryContext K G S H)

/-- The endoscopic torus embedding in the common coordinates. -/
abbrev dualEmbedding : PinnedDualTorus C.pinS →* ComplexGL C.L.n :=
  dualEmbeddingTransport C.ell C.jH

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem dualEmbedding_eq {j : PinnedDualTorus C.pinS →* ComplexGL C.L.n}
    (hj : IsCompatibleDualTori C.pinS C.pinH j C.jH C.ell.toAddMonoidHom) :
    C.dualEmbedding = j := MonoidHom.ext hj.torus

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem dualEmbedding_splitting : ∃ x s,
    IsLGroupSplitting C.L.group C.pinS (MonoidHom.id _) C.dualEmbedding x s := by
  obtain ⟨j, x, s, h, hj⟩ := C.dualS
  rw [C.dualEmbedding_eq hj]
  exact ⟨x, s, h⟩

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem exists_dual_point : ∃ t, C.dualEmbedding t = C.datum.s := by
  obtain ⟨_, _, h⟩ := C.dualEmbedding_splitting
  apply h.1.centralizer_le
  · have hm := C.datum.s_mem
    change C.datum.s * (1 : ComplexGL C.L.untwisted.n)⁻¹ ∈ C.L.untwisted.dual at hm
    rw [inv_one, mul_one] at hm
    exact hm
  · obtain ⟨_, _, hH⟩ := C.dualH
    intro t
    exact C.datum.commute_s_of_mem_dual (hH.1.torus_mem ((dualCongr C.ell).symm t))

/-- The unique torus lift of the element specified by the matrix datum. -/
def dualPoint : PinnedDualTorus C.pinS := C.exists_dual_point.choose

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem dualEmbedding_dualPoint : C.dualEmbedding C.dualPoint = C.datum.s :=
  C.exists_dual_point.choose_spec

local notation "PH" => C.pinH.toSplitPinning.rootDatum
local notation "PS" => C.pinS.toSplitPinning.rootDatum

theorem dualPoint_subsystem (hr : C.CarriesRoots) : C.IsKappaSubsystem C.dualPoint := by
  obtain ⟨eX, he⟩ := (C.carriesRoots_iff_isRootSubpairing).mp hr
  obtain ⟨_, _, h⟩ := C.dualEmbedding_splitting
  obtain ⟨xH, _, hH⟩ := C.dualH
  have hT := IsDualSplitting.transport C.datum.group PH (Equiv.refl _) eX C.ell
    C.pinH.toSplitPinning.base (xr' := xH) (fun _ => rfl) hH.2.1
  intro i
  refine (mem_endoscopic_roots_iff C.datum h.2.1 hT he C.dualEmbedding_dualPoint i).symm.trans ?_
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨k, hk, hk'⟩ := he.root j
    obtain rfl := (PS).root.injective (hk.symm.trans hj)
    exact ⟨j, hk'⟩
  · rintro ⟨j, hj⟩
    obtain ⟨k, hk, hk'⟩ := he.root j
    obtain rfl := (PS).coroot.injective (hk'.symm.trans hj)
    exact ⟨j, hk⟩

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem trivial_of_central {t : PinnedDualTorus C.pinS}
    (ht : C.dualEmbedding t ∈ Data.center C.L) (i : C.pinS.toSplitPinning.rootIndex) :
    t (ofAdd ((PS).coroot i)) = 1 := by
  obtain ⟨_, _, h⟩ := C.dualEmbedding_splitting
  have hn : (PS).coroot i ≠ 0 := by
    intro hh
    have htwo := (PS).root_coroot_two i
    rw [hh, map_zero] at htwo
    norm_num at htwo
  obtain ⟨u, hu, hd⟩ := (h.1.roots_eq _ hn).mpr ⟨i, rfl⟩
  by_contra hne
  apply hu
  let a : ℂ := t (ofAdd ((PS).coroot i))
  have ha : a - 1 ≠ 0 := fun h0 => hne (Units.ext (sub_eq_zero.mp h0))
  refine MonoidHom.ext fun d => ?_
  let c := toAdd d / (a - 1)
  have hc : a * c = c + toAdd d := by
    unfold c
    field_simp
    ring
  have hm : u (ofAdd c) * C.dualEmbedding t = C.dualEmbedding t * u (ofAdd c) :=
    Subgroup.mem_centralizer_iff.mp ht.2 _ (hd.1 (ofAdd c))
  have he := hd.2 t (ofAdd c)
  rw [← hm, mul_inv_cancel_right, toAdd_ofAdd] at he
  change u (ofAdd c) = u (ofAdd (a * c)) at he
  rw [hc, ofAdd_add, map_mul, ofAdd_toAdd] at he
  exact mul_eq_left.mp he.symm

/-- A central translate of the specified torus lift fixed by the endoscopic
Galois action on the dual torus. -/
def IsAdjustedPoint (kpt : PinnedDualTorus C.pinS) : Prop :=
  C.dualEmbedding (C.dualPoint * kpt⁻¹) ∈ Data.center C.L ∧
  ∀ σ : K ≃ₐ[F] K, dualAct (MonoidHom.id _)
    (cocharacterLattice.galoisRepresentation F K C.pinH.torus) σ
      ((dualCongr C.ell).symm kpt) = (dualCongr C.ell).symm kpt

private theorem commute_of_coboundary {M : Type*} [Group M] (s g z : M)
    (h : s * g * s⁻¹ = z * (g * z⁻¹ * g⁻¹) * g) :
    g * (z⁻¹ * s) * g⁻¹ = z⁻¹ * s := by
  have hh := congrArg (fun a => z⁻¹ * a * s * g⁻¹) h
  group at hh
  simpa only [mul_assoc, zpow_neg_one] using hh.symm

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem exists_adjustedPoint : ∃ kpt, C.IsAdjustedPoint kpt := by
  obtain ⟨z, hz, hc⟩ := C.datum.cohomologous
  obtain ⟨_, _, h⟩ := C.dualEmbedding_splitting
  obtain ⟨t, ht⟩ := h.1.centralizer_le z hz.1 fun u =>
    (Subgroup.mem_centralizer_iff.mp hz.2 _ (h.1.torus_mem u)).symm
  let kpt := t⁻¹ * C.dualPoint
  let j : PinnedDualTorus C.pinS →* ComplexGL C.L.untwisted.n := C.dualEmbedding
  have ht' : j t = z := ht
  have hk : j kpt = z⁻¹ * C.datum.s := by
    unfold kpt
    exact (map_mul j _ _).trans (congrArg₂ (· * ·)
      ((map_inv j t).trans (congrArg Inv.inv ht')) C.dualEmbedding_dualPoint)
  refine ⟨kpt, ?_, ?_⟩
  · have he : C.dualPoint * kpt⁻¹ = t :=
      mul_inv_eq_iff_eq_mul.mpr (mul_inv_cancel_left t C.dualPoint).symm
    rw [he, ht]
    exact hz
  · obtain ⟨_, sH, hH⟩ := C.dualH
    intro σ
    apply hH.1.injective
    rw [← hH.2.2]
    change sH σ * j kpt * (sH σ)⁻¹ = j kpt
    rw [hk]
    have hm := hH.2.1.section_mem σ
    have he := congrArg Prod.fst (C.datum.conj _ hm)
    change C.datum.s * sH σ * C.datum.s⁻¹ = C.datum.cocycle σ * sH σ at he
    have he' := hc _ (C.datum.le hm)
    change C.datum.cocycle σ = 1 * (z * (sH σ * z⁻¹ * (sH σ)⁻¹)) at he'
    rw [he', one_mul] at he
    exact commute_of_coboundary _ _ _ he

variable {C} {kpt : PinnedDualTorus C.pinS}

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem IsAdjustedPoint.coroot (hk : C.IsAdjustedPoint kpt) (i : C.pinS.toSplitPinning.rootIndex) :
    kpt (ofAdd ((PS).coroot i)) = C.dualPoint (ofAdd ((PS).coroot i)) := by
  have h := C.trivial_of_central hk.1 i
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one] at h
  exact h.symm

theorem IsAdjustedPoint.subsystem (hk : C.IsAdjustedPoint kpt) (hr : C.CarriesRoots) :
    C.IsKappaSubsystem kpt := by
  intro i
  exact (iff_of_eq (congrArg (· = 1) (hk.coroot i))).trans (C.dualPoint_subsystem hr i)

end Langlands.Endoscopy.LieTrace.OrdinaryContext
