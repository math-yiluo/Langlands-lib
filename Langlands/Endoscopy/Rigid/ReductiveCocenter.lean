import Langlands.Endoscopy.Rigid.ReductiveLattice
import Langlands.Endoscopy.Rigid.ReductivePullback
import Langlands.Endoscopy.LocalDuality.CocenterClassesProof
import Langlands.GroupScheme.FppfHomDescent
import Langlands.GroupScheme.ZExtensionPushout

/-! # The torus quotient of a rigid object with simply connected quotient derived group -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Rigid.ReductiveObject

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open _root_.CategoryTheory.Limits
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] {X : ReductiveObject F}

/-- The two torus quotients and the map induced between them. Here the map of the
corresponding derived groups is required to be an isomorphism. -/
structure Cocenter (X : ReductiveObject F) where
  Dbar : GroupScheme (Spec (CommRingCat.of F))
  dbar : Dbar ⟶ X.Gbar
  hd : IsDerivedSubgroup X.d
  hdbar : IsDerivedSubgroup dbar
  sc : IsSimplyConnected Dbar
  iso : IsIso (hd.map hdbar X.q)
  S : CommGroupScheme (Spec (CommRingCat.of F))
  Sbar : CommGroupScheme (Spec (CommRingCat.of F))
  tor : IsTorus S.toGrp
  tor_bar : IsTorus Sbar.toGrp
  f : X.G ⟶ S.toGrp
  b : X.Gbar ⟶ Sbar.toGrp
  hf : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.d) f
  hb : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range dbar) b
  q : S ⟶ Sbar
  sq : X.q ≫ b = f ≫ CommGroupScheme.groupHom q

variable (hX : X.IsValid K)

include hX in
theorem exists_cocenter (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q)
    (hsc : HasSimplyConnectedDerivedGroup X.Gbar) : Nonempty (Cocenter X) := by
  obtain ⟨E, e, he, hE⟩ := hsc
  have hd := hX.cover.isDerivedSubgroup
  have hD := derivedSubgroupSemisimple F _ _ _ hX.reductive hd
  have := hq.2.1
  have hc : IsCentral (kernelι X.q) := by
    apply (isCentral_iff_range_le_center _).2
    rw [hq.2.2.2]
    exact (isCentral_iff_range_le_center _).1 hX.central
  have hiso := hE.central_isogeny_isIso _ _ hD
    (hd.isCentralIsogeny_map he X.q hX.reductive hX.reductive_bar hc)
  obtain ⟨S, f, _, hf, hS, _⟩ := cocenterQuotientExistence F _ _ _ hX.reductive hd
  obtain ⟨B, b, _, hb, hB, _⟩ := cocenterQuotientExistence F _ _ _ hX.reductive_bar he
  have hk : kernelι f ≫ X.q ≫ b = 0 := by
    have : X.d ≫ X.q ≫ b = 0 := by
      rw [← Category.assoc, ← hd.map_comp he, Category.assoc, quotient_zero hb, comp_zero]
    have hmem : (kernelι f).hom.hom ∈ (SubgroupFunctor.range X.d).carrier _ := by
      rw [← hf.2.2.2]
      exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
    obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hmem
    apply Grp.hom_ext
    rw [Grp.comp_hom_hom (kernelι f), ← ha, Category.assoc, ← Grp.comp_hom_hom, this]
    exact MonObj.comp_one _
  have := hf.1
  have := hf.2.1
  have := hf.2.2.1
  obtain ⟨q, h, _⟩ := FppfHomDescent.existsUnique_hom f (X.q ≫ b) hk
  exact ⟨⟨E, e, hd, he, hE, hiso, S, B, hS, hB, f, b, hf, hb, Additive.ofMul q, h.symm⟩⟩

namespace Cocenter

variable (C : Cocenter X)

include C in
theorem sc_source : IsSimplyConnected X.D := by
  have := C.iso
  exact C.sc.of_iso (asIso (C.hd.map C.hdbar X.q))

/-- The scheme-theoretic intersection of `Z` with the derived group is trivial. -/
theorem mono (hm : Mono X.z.hom.hom) (hz : X.z ≫ X.q = 0) :
    Mono (X.z ≫ C.f).hom.hom := by
  apply ZExtensionPushout.mono_of_comp_eq_one
  intro T x hx
  have hmem : x ≫ X.z.hom.hom ∈ (SubgroupFunctor.range X.d).carrier T := by
    rw [← C.hf.2.2.2, mem_range_kernelι_iff, Category.assoc, ← Grp.comp_hom_hom]
    exact hx
  obtain ⟨d, hd⟩ := SubgroupFunctor.mem_range.mp hmem
  have he : d ≫ (C.hd.map C.hdbar X.q).hom.hom = 1 := by
    rw [C.hd.comp_map_eq_one_iff C.hdbar X.q, hd, Category.assoc,
      ← Grp.comp_hom_hom, hz]
    exact MonObj.comp_one _
  have := C.iso
  have : Mono (C.hd.map C.hdbar X.q).hom.hom := by infer_instance
  have hd1 : d = 1 := (cancel_mono (C.hd.map C.hdbar X.q).hom.hom).mp
    (he.trans (MonObj.one_comp _).symm)
  apply (cancel_mono X.z.hom.hom).mp
  rw [← hd, hd1, MonObj.one_comp, MonObj.one_comp]

/-- The induced rigid torus object. -/
def torus : TorusObject F := ⟨X.Z, C.S, C.Sbar, X.z ≫ C.f, C.q⟩

include hX in
theorem valid [IsAlgClosed K] (hz : X.z ≫ X.q = 0) : C.torus.IsValid K := by
  have hf := quotient_points (K := K) hX.reductive
    C.tor.isConnectedReductive_of_fieldSplitting C.hf
  have hb := quotient_points (K := K) hX.reductive_bar
    C.tor_bar.isConnectedReductive_of_fieldSplitting C.hb
  have sq := congrArg (fun a => a.hom.hom) C.sq
  change X.q.hom.hom ≫ C.b.hom.hom = C.f.hom.hom ≫ (CommGroupScheme.groupHom C.q).hom.hom at sq
  refine ⟨C.tor, C.tor_bar, C.mono hX.mono hz, hX.finite, ?_, ?_⟩
  · intro y
    obtain ⟨a, rfl⟩ := hb y
    obtain ⟨x, rfl⟩ := hX.surjective a
    refine ⟨x ≫ C.f.hom.hom, ?_⟩
    exact congrArg (fun g => x ≫ g) sq.symm
  · intro y
    obtain ⟨x, rfl⟩ := hf y
    change (x ≫ C.f.hom.hom) ≫ (CommGroupScheme.groupHom C.q).hom.hom = 1 ↔
      x ≫ C.f.hom.hom ∈ pointSubgroup K (X.z ≫ C.f)
    constructor
    · intro hx
      rw [Category.assoc, ← sq, ← Category.assoc] at hx
      have hmem : x ≫ X.q.hom.hom ∈ (SubgroupFunctor.range C.dbar).carrier _ := by
        rw [← C.hb.2.2.2, mem_range_kernelι_iff]
        exact hx
      obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hmem
      have := C.iso
      let u := C.hd.map C.hdbar X.q
      let d := a ≫ (inv u).hom.hom
      have hd : (d ≫ X.d.hom.hom) ≫ X.q.hom.hom = x ≫ X.q.hom.hom := by
        rw [Category.assoc, ← Grp.comp_hom_hom, ← C.hd.map_comp C.hdbar X.q]
        dsimp only [d, u]
        rw [Category.assoc, ← Grp.comp_hom_hom, IsIso.inv_hom_id_assoc, ha]
      have hk : (d ≫ X.d.hom.hom)⁻¹ * x ∈ pointSubgroup K X.z := by
        apply (hX.ker _).mp
        change ((d ≫ X.d.hom.hom)⁻¹ * x) ≫ X.q.hom.hom = 1
        rw [MonObj.mul_comp, GrpObj.inv_comp, hd, inv_mul_cancel]
      obtain ⟨w, hw⟩ := hk
      change w ≫ X.z.hom.hom = _ at hw
      refine ⟨w, ?_⟩
      change w ≫ X.z.hom.hom ≫ C.f.hom.hom = _
      rw [← Category.assoc, hw, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc,
        ← Grp.comp_hom_hom, quotient_zero C.hf]
      change (d ≫ (1 : X.D.X ⟶ C.S.X))⁻¹ * _ = _
      rw [MonObj.comp_one, inv_one, one_mul]
    · rintro ⟨w, hw⟩
      change w ≫ X.z.hom.hom ≫ C.f.hom.hom = x ≫ C.f.hom.hom at hw
      rw [← hw, Category.assoc, Category.assoc, ← sq, ← Category.assoc X.z.hom.hom X.q.hom.hom,
        ← Grp.comp_hom_hom X.z X.q, hz]
      change w ≫ (1 : X.Z.X ⟶ X.Gbar.X) ≫ C.b.hom.hom = 1
      rw [MonObj.one_comp, MonObj.comp_one]

variable [IsSepClosure F K]

theorem fundamental_bijective : Function.Bijective
    (fundamentalGroupMap F K X.G C.S.toGrp hX.reductive
      C.tor.isConnectedReductive_of_fieldSplitting C.f) :=
  (cocenterClasses torusFundamental F K _ _ _ _ C.hd C.sc_source _ C.tor _ C.hf).1

theorem fundamental_bar_bijective : Function.Bijective
    (fundamentalGroupMap F K X.Gbar C.Sbar.toGrp hX.reductive_bar
      C.tor_bar.isConnectedReductive_of_fieldSplitting C.b) :=
  (cocenterClasses torusFundamental F K _ _ _ _ C.hdbar C.sc _ C.tor_bar _ C.hb).1

end Cocenter

end Langlands.Endoscopy.Rigid.ReductiveObject
