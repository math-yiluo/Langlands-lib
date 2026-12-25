import Langlands.Stabilization.Geometric.UnipotentClass
import Langlands.Stabilization.Geometric.UnipotentUnitFibreProof
import Langlands.Stabilization.Geometric.CentralUnitWeightProof
import Langlands.Stabilization.Geometric.HeightConjugacyProof
import Langlands.Stabilization.Geometric.UnipotentFactorizationProof
import Langlands.Stabilization.Geometric.Descent.RowConjugation
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Classification of unipotent labels by local conjugacy -/

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open GlobalCentralTorus Descent

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)

private theorem tagged_conjugate_iff (Z : GlobalCentralTorus G)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) {i j : G.Index}
    (x : G.ComponentPoints S (G.indices S i)) (y : G.ComponentPoints S (G.indices S j)) :
    (⟨i, ConjClasses.mk x⟩ : Σ k, ConjClasses (G.ComponentPoints S (G.indices S k))) =
      ⟨j, ConjClasses.mk y⟩ ↔
    i = j ∧ ∃ h : Z.domain S (G.indices S i),
      (⟨G.indices S j, y⟩ : G.Points S) = ⟨G.indices S i, MulAut.conj h.val x⟩ := by
  constructor
  · intro he
    obtain rfl : i = j := congrArg Sigma.fst he
    have he' : ConjClasses.mk x = ConjClasses.mk y := eq_of_heq (Sigma.mk.inj he).2
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he')
    obtain ⟨h, hh⟩ := ((heightConjugacy G S).2 hS).2 Z (G.indices S i) g
    refine ⟨rfl, h, ?_⟩
    rw [hh, MulAut.conj_apply, hg]
  · rintro ⟨rfl, h, he⟩
    have hy : y = MulAut.conj h.val x := eq_of_heq (Sigma.mk.inj he).2
    have e := ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h.val, hy.symm⟩)
    rw [e]

private theorem factor_mem (a : RationalOrbit ζ S) (ha : D.orbital a.orbitalClass ∈ D.Γunip) :
    (⟨G.indices S a.i, G.rationalAt S a.i (a.s⁻¹ * a.x)⟩ : G.Points S) ∈ a.orbitalClass.val := by
  change Z.IsIdentityClass (Z.domain S) (D.semisimple _).val at ha
  rw [a.semisimple_orbital D] at ha
  obtain ⟨z, hz⟩ := (isIdentityClass_iff_mem_range a.mem_semisimpleClass).mp ha
  change Z.embedAt S (G.indices S a.i) z = G.rationalAt S a.i a.s at hz
  refine ⟨z⁻¹, 1, ?_⟩
  simp only [map_mul, map_inv, hz, Subgroup.coe_one, map_one, MulAut.one_apply]

private theorem label_eq_iff (K : ∀ i, Levels (G.component i).G)
    (hK : ∀ i, HyperspecialOutside S (K i)) (a b : RationalOrbit ζ S)
    (ha : D.orbital a.orbitalClass ∈ D.Γunip) (hb : D.orbital b.orbitalClass ∈ D.Γunip) :
    D.orbital a.orbitalClass = D.orbital b.orbitalClass ↔
      a.unipotentFactorClass = b.unipotentFactorClass := by
  unfold RationalOrbit.unipotentFactorClass
  rw [tagged_conjugate_iff Z a.arch]
  constructor
  · intro he
    obtain ⟨hi, z, ⟨_, ⟨h, _, hh⟩, _⟩, _⟩ := unipotentUnitFibre D K hK a b ha he
    exact ⟨hi, h, hh⟩
  · rintro ⟨_, h, hh⟩
    have hm := factor_mem D b hb
    have hm' : (⟨G.indices S b.i, G.rationalAt S b.i (b.s⁻¹ * b.x)⟩ : G.Points S) ∈
        a.orbitalClass.val := by
      rw [a.orbitalClass.eq_orbit_of_mem (factor_mem D a ha)]
      exact ⟨1, h, by rw [map_one, one_mul]; exact hh⟩
    exact congrArg D.orbital (Subtype.ext ((a.orbitalClass.eq_orbit_of_mem hm').trans
      (b.orbitalClass.eq_orbit_of_mem hm).symm))

private theorem elliptic_of_neutral_iso {C : Component F} {s : C.points}
    (hs : C.Semisimple s) (hi : IsIso (neutralι C.reductive s)) : C.Elliptic s := by
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  let := isAffine_of_isAffineHom C.G.X.hom
  obtain ⟨A, a, ha⟩ := exists_isSplitComponent C.G
  let e := asIso (neutralι C.reductive s)
  refine ⟨hs, A, a ≫ e.inv, ?_, ?_⟩
  · refine ⟨⟨(IsSplitSubtorus.comp_iso_iff a e.symm).mpr ha.1.1, ha.1.2.comp_iso e.symm⟩, ?_⟩
    intro B b hb t ht
    apply ha.2 B (b ≫ e.hom)
      ⟨(IsSplitSubtorus.comp_iso_iff b e).mpr hb.1, hb.2.comp_iso e⟩ t
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      congrArg (fun x => x ≫ e.hom) ht
  · change IsSplitComponent ((a ≫ e.inv) ≫ e.hom)
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem unipotentClass : UnipotentClassStatement.{u} := by
  intro F _ _ G Z ζ S T D K hK a ha
  have h := rationalUnipotentOrbit D a (K a.i) (hK a.i)
  obtain ⟨z, hz, _⟩ := h.1.mp ha
  obtain ⟨he, _, hout, _, hl, _⟩ := h.2.2 z.val hz
  have hw := centralUnitWeight (G.component a.i).reductive (Z.embed a.i) (Z.central a.i) z.val
  rw [he] at hz hl hout
  have hell : (G.component a.i).Elliptic a.s := by
    rw [← he]
    exact elliptic_of_neutral_iso (by rw [he]; exact a.jordan.1) hw.2.1
  refine ⟨hell, a.mem_Γell D hell, a.admissibleΓ_of_unip ha, ?_, ?_, ?_,
    fun b hb => label_eq_iff D K hK a b ha hb, ?_⟩
  · rw [← he, hw.2.2.2.2.2.2 S (K a.i), ite_eq_left z.property]
  · exact Eq.mp (congrArg (fun x : (G.component a.i).points =>
      ∀ H : Subgroup (RationalComponents (G.component a.i).reductive x), Nat.card H = 1) he)
      hw.2.2.2.2.2.1
  · obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
    have hS : S.Nonempty := ⟨_, a.arch w⟩
    have hf := rationalTorusFibre hS a.i a.s a.semisimpleClass a.mem_semisimpleClass
    apply hf.2.2
    change Z.IsIdentityClass (Z.domain S) (D.semisimple _).val at ha
    rwa [a.semisimple_orbital D] at ha
  · let b := RationalOrbit.ofUnipotent ζ a.arch a.i _ hz hl
      ((unipotentBounded (F := F)).2 a S a.arch)
    refine ⟨b, rfl, rfl, ?_, (exists_congr hout).symm⟩
    exact congrArg D.orbital (Subtype.ext ((b.orbitalClass.eq_orbit_of_mem b.mem_orbitalClass).trans
      (a.orbitalClass.eq_orbit_of_mem (factor_mem D a ha)).symm))

end Langlands.Stabilization.Geometric
