import Langlands.Topology.LocallyProfiniteProof
import Langlands.Covering.KazhdanPatterson.KPCharacterCopies
import Langlands.Representation.Clifford.CoinductionIsotypic
import Langlands.Representation.Unitary.FiniteIndexOccurrence
import Langlands.Representation.Smooth.Admissibility.FiniteLengthReduction
import Langlands.Representation.Classification.FiniteLengthProof
import Langlands.Representation.CuspidalSupport.QuasicuspidalFiniteLengthProof

/-! # Local character detection through a finite-index subgroup -/

noncomputable section

namespace Langlands.KazhdanPatterson.ProductDetection

open _root_.Representation FiniteLengthAssembly Clifford
open FiniteRepresentation.Induction (Cosets)
open scoped MonoidAlgebra

variable {G L V : Type} [Group G] [Group L] [AddCommGroup V] [Module ℂ V]

section Length

private noncomputable abbrev scalarModule (M : Type) [AddCommGroup M] [Module ℂ[G] M] :
    @Module ℂ (RestrictScalars ℂ ℂ[G] M) _ AddCommGroup.toAddCommMonoid :=
  RestrictScalars.module ℂ ℂ[G] M

attribute [local instance] scalarModule

variable (N : Subgroup G) [N.Normal] [N.FiniteIndex]

set_option backward.isDefEq.respectTransparency false in
private def restrictionMap {M P : Type} [AddCommGroup M] [Module ℂ[G] M]
    [AddCommGroup P] [Module ℂ[G] P] (f : M →ₗ[ℂ[G]] P) :
    IntertwiningMap ((ofModule (k := ℂ) (G := G) M).comp N.subtype)
      ((ofModule (k := ℂ) (G := G) P).comp N.subtype) where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := f.map_smul (algebraMap ℂ ℂ[G] c) x
  isIntertwining' g := by ext; apply f.map_smul

set_option backward.isDefEq.respectTransparency false in
private theorem length_module {M : Type} [AddCommGroup M] [Module ℂ[G] M]
    (h : IsFiniteLength ℂ[G] M) :
    IsFiniteLength ℂ[N] (asModule ((ofModule (k := ℂ) (G := G) M).comp N.subtype)) := by
  induction h with
  | @of_subsingleton M _ _ _ =>
    have : Subsingleton (RestrictScalars ℂ ℂ[G] M) :=
      (RestrictScalars.addEquiv ℂ ℂ[G] M).injective.subsingleton
    have : Subsingleton (asModule ((ofModule (k := ℂ) (G := G) M).comp N.subtype)) := this
    exact .of_subsingleton
  | @of_simple_quotient M _ _ S _ _ ih =>
    let ρ := ofModule (k := ℂ) (G := G) (M ⧸ S)
    have hi : ρ.IsIrreducible :=
      (isSimpleModule_iff_irreducible_ofModule (M ⧸ S)).mp inferInstance
    have hq : IsFiniteLength ℂ[N] (asModule (ρ.comp N.subtype)) := by
      have := FiniteIndexRestriction.isSemisimpleModule_asModule ρ N hi
      exact (IsSemisimpleModule.finite_tfae.out 1 4).mp
        (FiniteIndexRestriction.finite_asModule ρ N hi)
    let i := IntertwiningMap.equivLinearMapAsModule _ _ (restrictionMap N S.subtype)
    let p := IntertwiningMap.equivLinearMapAsModule _ _ (restrictionMap N S.mkQ)
    have hex : Function.Exact i p := by
      intro x
      change S.mkQ (show M from x) = 0 ↔ (show M from x) ∈ Set.range S.subtype
      simp [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have he := Module.length_eq_add_of_exact i p S.injective_subtype S.mkQ_surjective hex
    rw [← Module.length_ne_top_iff] at ih hq ⊢
    rw [he]
    simpa only [ne_eq, ENat.add_eq_top, not_or] using And.intro ih hq

/-- Finite length is preserved on restriction to a normal subgroup of finite index. -/
theorem length_restrict (ρ : Representation ℂ G V) (hl : IsFiniteLength ℂ[G] ρ.asModule) :
    IsFiniteLength ℂ[N] (asModule (ρ.comp N.subtype)) := by
  let f := representationToModuleIntertwiner ρ
  let i : IntertwiningMap (ρ.comp N.subtype)
      ((ofModule (k := ℂ) (G := G) ρ.asModule).comp N.subtype) :=
    ⟨f.toLinearMap, fun g => f.isIntertwining' g.val⟩
  exact finiteLength_of_injective i ((RestrictScalars.addEquiv ℂ ℂ[G] ρ.asModule).symm.injective.comp
    ρ.asModuleEquiv.symm.injective) (length_module N hl)

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- Coinduction through a normal subgroup of finite index preserves finite length. -/
theorem length_coind (ρ : Representation ℂ N V) (hl : IsFiniteLength ℂ[N] ρ.asModule) :
    IsFiniteLength ℂ[G] (ρ.coind N.subtype).asModule := by
  apply CuspidalSupport.QuasicuspidalFiniteLength.finiteLength_of_restriction _ N
  let e := coindRestrictionEquiv N ρ
  apply finiteLength_of_injective e.toIntertwiningMap e.toLinearEquiv.injective
  let σ := fun q : Cosets N => conjugateRepresentation N ρ q.out
  apply (piAsModuleEquiv σ).symm.isFiniteLength
  have h (q : Cosets N) := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (show IsFiniteLength ℂ[N] (σ q).asModule from
      (finiteLength_comp_surjective_iff ρ (MulAut.conjNormal q.out).toMonoidHom
        (MulAut.conjNormal q.out).surjective).mp hl)
  have : ∀ q : Cosets N, IsNoetherian ℂ[N] (σ q).asModule := fun q => (h q).1
  have : ∀ q : Cosets N, IsArtinian ℂ[N] (σ q).asModule := fun q => (h q).2
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

end Length

open _root_.Topology Filter JacquetLanglands HarmonicAnalysis MeasureTheory

variable [TopologicalSpace G] [TopologicalSpace L] [IsTopologicalGroup G] [IsTopologicalGroup L]
    [T2Space G] [T2Space L] [LocallyCompactSpace G] [LocallyCompactSpace L]
    [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace L]

/-- The nonzero characters under consideration can be detected arbitrarily near one on `S`. -/
def DetectsNearOne (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] (S : Set G) : Prop :=
  ∀ (J : SmoothRep.{0, 0, 0} ℂ G) (ha : J.IsAdmissible), J.HasFiniteLength → Nontrivial J →
    ∀ U ∈ 𝓝 (1 : G), ∃ x ∈ S ∩ U, ∃ a : ℂ, a ≠ 0 ∧ HasCharacterValue J.representation ha x a

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable (N : OpenSubgroup G) [N.toSubgroup.Normal] [N.toSubgroup.FiniteIndex]
  (f : N.toSubgroup →* L) (π : Representation ℂ L V)

private def coindCopies (T : OpenSubgroup N.toSubgroup) (y : Cosets N.toSubgroup → L)
    (hy : ∀ q : Cosets N.toSubgroup, ∀ t : T.toSubgroup,
      f (MulAut.conjNormal q.out (t : N.toSubgroup)) = y q * f t * (y q)⁻¹) :
    Copies (Cosets N.toSubgroup)
      ((coind N.toSubgroup.subtype (π.comp f)).comp
        (N.toSubgroup.subtype.comp T.toSubgroup.subtype)) (π.comp (f.comp T.toSubgroup.subtype)) where
  equiv := (coindRestrictionEquiv N.toSubgroup (π.comp f)).toLinearEquiv.trans
    (LinearEquiv.piCongrRight fun q => LinearMap.GeneralLinearGroup.toLinearEquiv (π.asGroupHom (y q)⁻¹))
  intertwine := by
    intro t v q
    let e := coindRestrictionEquiv N.toSubgroup (π.comp f)
    have he := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap t.val v
    have hq : e (coind N.toSubgroup.subtype (π.comp f) t.val.val v) q =
        π (f (MulAut.conjNormal q.out t.val)) (e v q) := congrFun he q
    change π (y q)⁻¹ (e (coind N.toSubgroup.subtype (π.comp f) t.val.val v) q) =
      π (f t) (π (y q)⁻¹ (e v q))
    rw [hq]
    rw [hy q t, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      Representation.inv_self_apply]

set_option maxHeartbeats 800000 in
/-- Suppose a continuous open homomorphism on a normal open subgroup of finite
index is locally injective, has normal image of finite index and locally carries
each ambient conjugation to a conjugation. Detection in the ambient group then
gives a nonzero character value at the image of a point in the detecting set. -/
theorem DetectsNearOne.transfer [SecondCountableTopology G] {S : Set G}
    (h : DetectsNearOne G S) (hc : Continuous f) (ho : IsOpenMap f)
    (hi : ∃ U ∈ 𝓝 (1 : N.toSubgroup), Set.InjOn f U)
    [f.range.Normal] [f.range.FiniteIndex]
    (hconj : ∀ g : G, ∃ l : L, ∀ᶠ t : N.toSubgroup in 𝓝 1,
      f (MulAut.conjNormal g t) = l * f t * l⁻¹)
    (ha : IsAdmissible π) (hl : IsFiniteLength ℂ[L] π.asModule) (hn : Nontrivial V) :
    ∃ t : N.toSubgroup, t.val ∈ S ∧ ∃ a : ℂ, a ≠ 0 ∧ HasCharacterValue π ha (f t) a := by
  classical
  have : LocallyCompactSpace N.toSubgroup := N.isClosed.locallyCompactSpace
  let σ : Representation ℂ N.toSubgroup V := π.comp f
  let J := σ.coind N.toSubgroup.subtype
  have hσ := admissible_comp_open f hc ho ha
  have hJ := isAdmissible_coind_of_finiteIndex N σ hσ
  have hlJ : IsFiniteLength ℂ[G] J.asModule := length_coind N.toSubgroup σ
    ((finiteLength_comp_surjective_iff (π.comp f.range.subtype) f.rangeRestrict
      f.rangeRestrict_surjective).mp (length_restrict f.range π hl))
  have : Nonempty (Cosets N.toSubgroup) := ⟨FiniteRepresentation.Induction.coset N.toSubgroup 1⟩
  have hnJ : Nontrivial (coindV N.toSubgroup.subtype σ) :=
    (coindRestrictionEquiv N.toSubgroup σ).toLinearEquiv.surjective.nontrivial
  choose y hy using fun q : Cosets N.toSubgroup => hconj q.out
  obtain ⟨U, hU, hUinj⟩ := hi
  obtain ⟨T, -, hT⟩ := ((Topology.LocallyProfiniteProof.vanDantzig N.toSubgroup).mp
    Topology.isLocallyProfinite_of_mathlib).2 _ (inter_mem hU (iInter_mem.mpr hy))
  let i := N.toSubgroup.subtype.comp T.toSubgroup.subtype
  let j := f.comp T.toSubgroup.subtype
  have he : IsOpenEmbedding i := N.isOpen.isOpenEmbedding_subtypeVal.comp
    T.isOpen.isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding j := isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hc.comp continuous_subtype_val, fun x z hx => Subtype.ext
      (hUinj (hT x.property).1 (hT z.property).1 hx),
      ho.comp T.isOpen.isOpenEmbedding_subtypeVal.isOpenMap⟩
  have : LocallyCompactSpace T.toSubgroup := T.isClosed.locallyCompactSpace
  have : SecondCountableTopology T.toSubgroup := he.isEmbedding.secondCountableTopology
  let e := coindCopies N f π T y (fun q t => Set.mem_iInter.mp (hT t.property).2 q)
  obtain ⟨x, ⟨hx, t, rfl⟩, a, hne, hv⟩ := h (SmoothRep.of J hJ.1) hJ hlJ hnJ (Set.range i)
    (he.isOpen_range.mem_nhds ⟨1, map_one i⟩)
  have hv' := e.value _ (admissible_comp_open j hj.continuous hj.isOpenMap ha)
    (restrict_value i he J hJ hv)
  refine ⟨t.val, hx, a / (Fintype.card (Cosets N.toSubgroup) : ℂ), div_ne_zero hne (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ?_⟩
  let _ := borel L
  have : BorelSpace L := ⟨rfl⟩
  intro μ _
  exact BaseChange.CompactCharacterBound.HasCharacterValue.hasLocalValue_of_openEmbedding
    j hj π ha _ hv' μ

end Langlands.KazhdanPatterson.ProductDetection
