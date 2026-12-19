import Langlands.Endoscopy.Weighted.IntegralFixedReduction
import Langlands.Geometry.Building.TameDescent.CyclicFixedSmooth
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Torus.RelativeMultiplicativeTypeCentralizerReductive
import Langlands.GroupScheme.Reductive.IdentityComponentClopenProof
import Langlands.GroupScheme.IntegralModel.RelativeComponentConstruction
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.AlgebraicGeometry.Picard.FieldGroupOpenSubgroupClosedProof

/-! # Proof of `IntegralFixedReductionStatement` -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.Geometry.Building

/-- Fixed-point representations are transported along a base change followed by an
isomorphism compatible with the two actions. -/
private theorem isFixedPointRepresentation_baseChange_iso {S S' : Scheme.{u}} (b : S' ⟶ S)
    {H C : GroupScheme S} {H' : GroupScheme S'} {Θ : Type u} [Group Θ]
    {θ : Θ →* Aut H} {θ' : Θ →* Aut H'} {i : C ⟶ H}
    (hi : IsFixedPointRepresentation θ i) (e : (GroupScheme.baseChange b).obj H ≅ H')
    (he : ∀ t, (GroupScheme.baseChange b).map (θ t).asIso.hom ≫ e.hom =
      e.hom ≫ (θ' t).asIso.hom) :
    IsFixedPointRepresentation θ' ((GroupScheme.baseChange b).map i ≫ e.hom) := by
  let B := GroupScheme.baseChange b
  let : Mono i.hom.hom := hi.1
  let : Mono (B.map i).hom.hom := by
    change Mono ((Over.pullback b).map i.hom.hom)
    infer_instance
  let e' : (B.obj H).X ≅ H'.X := (Grp.forget (Over S')).mapIso e
  let : IsIso e'.hom := e'.isIso_hom
  have hehom : e'.hom = e.hom.hom.hom := rfl
  refine ⟨?_, fun T y => ?_⟩
  · rw [Grp.comp_hom_hom, ← hehom]
    exact mono_comp _ _
  let y' := y ≫ e'.inv
  have hy : y' ≫ e'.hom = y := by
    change (y ≫ e'.inv) ≫ e'.hom = y
    rw [Category.assoc, e'.inv_hom_id, Category.comp_id]
  have hfactor :
      (∃ z, z ≫ (B.map i ≫ e.hom).hom.hom = y) ↔
        ∃ z, z ≫ (B.map i).hom.hom = y' := by
    simp only [Grp.comp_hom_hom, ← hehom]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, (cancel_mono e'.hom).mp ((Category.assoc _ _ _).trans (hz.trans hy.symm))⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, (Category.assoc _ _ _).symm.trans
        ((congrArg (fun w => w ≫ e'.hom) hz).trans hy)⟩
  rw [hfactor, ← SubgroupFunctor.mem_range, SubgroupFunctor.range_baseChangeHom,
    SubgroupFunctor.mem_baseChange, SubgroupFunctor.mem_range, hi.2]
  apply forall_congr'
  intro t
  have hcomp :
      y' ≫ (B.map (θ t).asIso.hom).hom.hom ≫ e'.hom =
        y ≫ (θ' t).asIso.hom.hom.hom := by
    have ht := congrArg (fun f : B.obj H ⟶ H' => f.hom.hom) (he t)
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← hehom] at ht
    rw [ht, ← Category.assoc, hy]
  rw [← baseChangePointsEquiv_comp, (baseChangePointsEquiv b H T).apply_eq_iff_eq,
    ← cancel_mono e'.hom, Category.assoc, hcomp, hy]

/-- Over a field, a homomorphism of group schemes which is an open immersion into a group
locally of finite type is also a closed immersion: an open subgroup is closed. -/
theorem isClosedImmersion_of_isOpenImmersion_of_field {k : Type u} [Field k]
    {C D : GroupScheme (Spec (CommRingCat.of k))} [LocallyOfFiniteType C.X.hom]
    (j : D ⟶ C) [IsOpenImmersion j.hom.hom.left] : IsClosedImmersion j.hom.hom.left := by
  apply IsClosedImmersion.of_isPreimmersion
  refine fieldGroupOpenSubgroupClosed k C.X (Set.range j.hom.hom.left)
    (IsOpenImmersion.isOpen_range _) ?_
  intro K _ _ b p q hp hq
  have hp' := FiniteEtaleImage.liftOver_fac j.hom.hom p hp
  have hq' := FiniteEtaleImage.liftOver_fac j.hom.hom q hq
  have hpq : p * q⁻¹ = (FiniteEtaleImage.liftOver j.hom.hom p hp *
      (FiniteEtaleImage.liftOver j.hom.hom q hq)⁻¹) ≫ j.hom.hom := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, hp', hq']
  rw [hpq]
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (Scheme.Hom.comp_apply _ _ x).symm.trans (by rw [← Over.comp_left])⟩

/-- Over a field, two connected group schemes which embed as open subgroups of a smooth affine
group `C`, one of them also closed, are isomorphic compatibly with the embeddings: both are the
identity component `C⁰`. -/
theorem exists_iso_of_isOpenImmersion_of_connected {k : Type u} [Field k]
    {C N D : GroupScheme (Spec (CommRingCat.of k))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
    [ConnectedSpace N.X.left] [ConnectedSpace D.X.left]
    (ν : N ⟶ C) [IsOpenImmersion ν.hom.hom.left] [IsClosedImmersion ν.hom.hom.left]
    (j : D ⟶ C) [IsOpenImmersion j.hom.hom.left] :
    ∃ ψ : D ≅ N, ψ.hom ≫ ν = j := by
  have : IsClosedImmersion j.hom.hom.left := isClosedImmersion_of_isOpenImmersion_of_field j
  refine ⟨IdentityComponent.isoOfIsOpenImmersion C j ≪≫
    (IdentityComponent.isoOfIsOpenImmersion C ν).symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    IdentityComponent.isoOfIsOpenImmersion_inv_comp,
    IdentityComponent.isoOfIsOpenImmersion_hom_identityComponentι]

/-- An integer prime to the residue characteristic of a nonarchimedean local field is a unit
of its valuation ring. -/
theorem isUnit_natCast_of_coprime_residueChar {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {m : ℕ}
    (h : (residueChar F).Coprime m) : IsUnit (m : 𝒪[F]) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [map_natCast]
  intro h0
  have hdvd : ringChar 𝓀[F] ∣ m := (CharP.cast_eq_zero_iff 𝓀[F] (ringChar 𝓀[F]) m).mp h0
  exact (residueChar_prime F).one_lt.ne' (Nat.Coprime.eq_one_of_dvd h hdvd)

section Model

variable {R K : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- **Reductive integral model of the neutral fixed group.** Let `M` be a reductive model over
a Noetherian domain `R` of a group `G` over its fraction field, and let `α` be an automorphism
of `G` of order dividing `m`, with `m` a unit in `R`, which extends to an automorphism of `M`.
Granting `FiniteFixedReductiveStatement`, every connected open subgroup `i : D ⟶ G` of the
fixed group `G^α` has a reductive model which maps to `M` over `i` as a closed subgroup and
whose integral points are the points of `D` with integral image. -/
theorem exists_reductive_neutralFixedModel (hField : FiniteFixedReductiveStatement.{u})
    {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)
    (hM : IsReductive M.group) (α : Aut G) (m : ℕ) (hm : 0 < m) (hmR : IsUnit (m : R))
    (hαm : α ^ m = 1) (f : M.Hom M α.asIso.hom) (hf : IsIso f.hom)
    {D : GroupScheme (Spec (CommRingCat.of K))} (i : D ⟶ G) (hi : IsConnectedFixed α i) :
    ∃ (N : IntegralModel R K D) (e : N.Hom M i),
      IsReductive N.group ∧ IsClosedSubgroup e.hom ∧
        N.integralPoints = M.integralPoints.comap (rationalPoints.map i) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let b := Spec.algebraMap R K
  let B := GroupScheme.baseChange b
  -- Automorphisms of the model, transported to the generic group.
  let Φ : Aut M.group →* Aut G :=
    (Aut.autMulEquivOfIso M.genericIso).toMonoidHom.comp (B.mapAut M.group)
  have hΦ (a : Aut M.group) :
      (Φ a).asIso.hom = M.genericIso.inv ≫ B.map a.asIso.hom ≫ M.genericIso.hom := rfl
  have hΦinj : Function.Injective Φ := by
    intro a a' h
    have h1 : B.map a.asIso.hom = B.map a'.asIso.hom := by
      have h2 := congrArg (fun x : Aut G => M.genericIso.hom ≫ x.asIso.hom ≫ M.genericIso.inv) h
      simpa only [hΦ, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id,
        Category.comp_id] using h2
    exact Aut.ext (Iso.ext (IntegralModel.hom_eq_of_generic (M := M) (N := M) h1))
  let A : Aut M.group := Aut.of (asIso f.hom)
  have hΦA : Φ A = α := by
    refine Aut.ext (Iso.ext ?_)
    rw [hΦ]
    change M.genericIso.inv ≫ B.map f.hom ≫ M.genericIso.hom = α.asIso.hom
    rw [f.generic_comm, Iso.inv_hom_id_assoc]
  have hAm : A ^ m = 1 := hΦinj (by rw [map_pow, hΦA, hαm, map_one])
  -- The cyclic group of order `m` acting through `A`.
  let Θ : Type u := ULift.{u} (Multiplicative (ZMod m))
  let fZ : ℤ →+ Additive (Aut M.group) := zmultiplesHom _ (Additive.ofMul A)
  have hfZ : fZ m = 0 := by
    change ((m : ℕ) : ℤ) • Additive.ofMul A = 0
    rw [← ofMul_zpow, zpow_natCast, hAm, ofMul_one]
  let θ₀ : Multiplicative (ZMod m) →* Aut M.group :=
    AddMonoidHom.toMultiplicativeLeft (ZMod.lift m ⟨fZ, hfZ⟩)
  let θ : Θ →* Aut M.group := θ₀.comp MulEquiv.ulift.toMonoidHom
  let s : Θ := ULift.up (Multiplicative.ofAdd 1)
  have hθs : θ s = A := by
    change Additive.toMul ((ZMod.lift m ⟨fZ, hfZ⟩) 1) = A
    rw [← Int.cast_one, ZMod.lift_coe]
    change Additive.toMul ((1 : ℤ) • Additive.ofMul A) = A
    rw [one_zsmul, toMul_ofMul]
  have hs : ∀ t : Θ, t ∈ Subgroup.zpowers s := by
    intro t
    refine ⟨((Multiplicative.toAdd t.down).val : ℤ), ?_⟩
    apply MulEquiv.ulift.injective
    change (Multiplicative.ofAdd (1 : ZMod m)) ^ (((Multiplicative.toAdd t.down).val : ℤ)) =
      t.down
    rw [← ofAdd_zsmul, zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have : IsCyclic Θ := ⟨⟨s, fun t => Subgroup.mem_zpowers_iff.mp (hs t)⟩⟩
  have hcard : Fintype.card Θ = m := by
    simp [Θ, Fintype.card_ulift, Fintype.card_multiplicative, ZMod.card]
  have hnR : IsUnit (Fintype.card Θ : CommRingCat.of R) := by
    rw [hcard]
    exact hmR
  have : Smooth M.group.X.hom := hM.smooth
  -- The smooth closed fixed subgroup `C` of `M` and its relative identity component `N`.
  obtain ⟨C, c, hc, hccl, hCsm⟩ := cyclicFixedSubgroupSmooth (CommRingCat.of R) M.group Θ hnR θ
  have : Smooth C.X.hom := hCsm
  have : IsClosedImmersion c.hom.hom.left := hccl
  have : IsAffineHom C.X.hom := by
    have h : IsAffineHom (c.hom.hom.left ≫ M.group.X.hom) := inferInstance
    simpa only [Over.w] using h
  obtain ⟨N, n, hn, hNsm, hNgc⟩ := RelativeIdentityComponent.smoothExistence _ C hCsm
  have : IsOpenImmersion n.hom.hom.left := hn.isOpenImmersion
  -- Residue fibres of `N` are connected reductive.
  have hfib : ∀ x : Spec (CommRingCat.of R),
      IsConnectedReductive (RelativeIdentityComponent.residueFiber N x) := by
    intro x
    let bx := (Spec (CommRingCat.of R)).fromSpecResidueField x
    let Bx := GroupScheme.baseChange bx
    have hMx := hM.isConnectedReductive_residueFiber x
    have hrep : IsFixedPointRepresentation ((Bx.mapAut M.group).comp θ)
        (Bx.map c ≫ (Iso.refl _).hom) :=
      isFixedPointRepresentation_baseChange_iso bx hc (Iso.refl _) (fun t => by
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        rfl)
    rw [Iso.refl_hom, Category.comp_id] at hrep
    let φx : CommRingCat.of R ⟶ (Spec (CommRingCat.of R)).residueField x :=
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial ≫ (Spec (CommRingCat.of R)).residue x
    have hcard' : (Nat.card Θ : (Spec (CommRingCat.of R)).residueField x) ≠ 0 := by
      rw [Nat.card_eq_fintype_card, hcard]
      have hu := hmR.map φx.hom
      rw [map_natCast] at hu
      exact hu.ne_zero
    have : IsSeparated (RelativeIdentityComponent.residueFiber M.group x).X.hom :=
      (inferInstance : IsSeparated (pullback.snd M.group.X.hom bx))
    obtain ⟨hsm, hred⟩ := hField _ _ hMx Θ hcard' _ _ _ hrep hrep.isClosedSubgroup
    have haff : IsAffineHom (pullback.snd C.X.hom bx) := inferInstance
    exact IsConnectedReductive.of_isOpenImmersion_range_eq_identitySet
      (C := RelativeIdentityComponent.residueFiber C x) (hsm := hsm) (haff := haff) (Bx.map n)
      (hj := isOpenImmersion_baseChange_map bx n)
      (RelativeIdentityComponent.range_residueFiberInclusion C n hn x) hred
  obtain ⟨hNred, hncl, -⟩ := identityComponentClopen _ C N n hn hfib
  have : IsClosedImmersion n.hom.hom.left := hncl
  have : IsAffineHom N.X.hom := hNred.isAffineHom
  have : GeometricallyConnected N.X.hom := hNgc
  -- The generic fibre of `C` represents the fixed points of `α`.
  have hrepK : IsFixedPointRepresentation (Φ.comp θ) (B.map c ≫ M.genericIso.hom) :=
    isFixedPointRepresentation_baseChange_iso b hc M.genericIso (fun t => by
      change B.map (θ t).asIso.hom ≫ _ = _ ≫ (Φ (θ t)).asIso.hom
      rw [hΦ, Iso.hom_inv_id_assoc])
  have hrepG : (endomorphismFixedSubgroup α.asIso.hom).IsRepresentedBy
      (B.map c ≫ M.genericIso.hom) := by
    have h := (isFixedPointRepresentation_iff_endomorphismFixed (Φ.comp θ) _ hs).mp hrepK
    rwa [MonoidHom.comp_apply, hθs, hΦA] at h
  obtain ⟨hDconn, C', f', j', hf'rep, hj'open, hj'f⟩ := hi
  have : ConnectedSpace D.X.left := hDconn
  have : IsOpenImmersion j'.hom.hom.left := hj'open
  let φ : C' ≅ B.obj C := hf'rep.isoOfIsRepresentedBy hrepG
  have hφ : φ.hom ≫ B.map c ≫ M.genericIso.hom = f' :=
    hf'rep.isoOfIsRepresentedBy_hom_comp hrepG
  -- `D` and the generic fibre of `N` are both the identity component of the generic fibre of `C`.
  have : IsIso φ.hom.hom.hom.left := (Grp.forget _ ⋙ Over.forget _).map_isIso φ.hom
  have : IsOpenImmersion (j' ≫ φ.hom).hom.hom.left := by
    rw [Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have : IsOpenImmersion (B.map n).hom.hom.left := isOpenImmersion_baseChange_map b n
  have : IsClosedImmersion (B.map n).hom.hom.left :=
    IsClosedSubgroup.baseChange (b := b) (show IsClosedSubgroup n from hncl)
  have : ConnectedSpace (B.obj N).X.left := connectedSpace_baseChange_of_geometricallyConnected N b
  have : Smooth (B.obj C).X.hom := (inferInstance : Smooth (pullback.snd C.X.hom b))
  have : IsAffineHom (B.obj C).X.hom := (inferInstance : IsAffineHom (pullback.snd C.X.hom b))
  obtain ⟨ψ, hψ⟩ := exists_iso_of_isOpenImmersion_of_connected (B.map n) (j' ≫ φ.hom)
  -- The model and its homomorphism to `M`.
  have : Smooth N.X.hom := hNsm
  let NM : IntegralModel R K D :=
    { group := N
      genericIso := ψ.symm }
  let e : NM.Hom M i :=
    { hom := n ≫ c
      generic_comm := by
        change B.map (n ≫ c) ≫ M.genericIso.hom = ψ.inv ≫ i
        rw [← hj'f, ← hφ, Functor.map_comp, ← Category.assoc j', ← hψ]
        simp only [Category.assoc, Iso.inv_hom_id_assoc] }
  have he : IsClosedSubgroup e.hom := by
    change IsClosedImmersion (n ≫ c).hom.hom.left
    rw [Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  exact ⟨NM, e, hNred, he, e.integralPoints_eq_comap he⟩

end Model

/-- The target statement follows from the field-case statement on finite-group fixed
points and the statement on fixed hyperspecial cosets. -/
theorem integralFixedReduction : IntegralFixedReductionStatement.{u} := by
  intro hField hCoset F _ _ _ _ _ G hG M hM hW α m hm hcop hαm hf D i hi j
  obtain ⟨f, hfiso⟩ := hf
  obtain ⟨N, e, hNred, he, hpts⟩ := exists_reductive_neutralFixedModel hField M hM α m hm
    (isUnit_natCast_of_coprime_residueChar hcop) hαm f hfiso i hi
  exact ⟨⟨N, e, hNred, he, hpts⟩,
    hCoset F G hG M hM hW α m hm hcop hαm ⟨f, hfiso⟩ D i hi N e hNred he hpts⟩

end Langlands.Endoscopy.Weighted
