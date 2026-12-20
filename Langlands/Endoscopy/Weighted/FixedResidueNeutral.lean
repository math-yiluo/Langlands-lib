import Langlands.Endoscopy.Weighted.IntegralFixedReductionProof
import Langlands.GroupScheme.IntegralModel.GenericCoordinates

/-! # Fixed integral points with trivial reduction lie in the neutral fixed group -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme Langlands.Geometry.Building AlgebraicGeometry.PointTopology

/-- Fixed-point representations are transported along a base change followed by an
isomorphism compatible with the two actions. -/
private theorem fixedPointRepresentation_baseChange {S S' : Scheme.{u}} (b : S' ⟶ S)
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

section Model

variable {R K : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- Let `M` be a smooth model over a Noetherian domain `R` of a group `G` over its fraction field
`K`, and `α` an automorphism of `G` of order dividing a unit `m` of `R` that extends to an
automorphism `f` of `M`. The fixed points of `f` are represented by a closed subgroup `C` of `M`,
which has a relative identity component `N`, and the generic fibre of `N` is identified with
every neutral representative `D` of the fixed group of `α`, compatibly with the maps to `G`. -/
theorem exists_neutralFixedComponent {G : GroupScheme (Spec (CommRingCat.of K))}
    (M : IntegralModel R K G) [Smooth M.group.X.hom] (α : Aut G) (m : ℕ) (hm : 0 < m)
    (hmR : IsUnit (m : R)) (hαm : α ^ m = 1) (f : M.Hom M α.asIso.hom) (hf : IsIso f.hom)
    {D : GroupScheme (Spec (CommRingCat.of K))} (i : D ⟶ G) (hi : IsConnectedFixed α i) :
    ∃ (C N : GroupScheme (Spec (CommRingCat.of R))) (c : C ⟶ M.group) (n : N ⟶ C)
      (ψ : D ≅ (GroupScheme.baseChange (Spec.algebraMap R K)).obj N),
      (endomorphismFixedSubgroup f.hom).IsRepresentedBy c ∧
        IsRelativeIdentityComponent C n ∧
        ψ.hom ≫ (GroupScheme.baseChange (Spec.algebraMap R K)).map (n ≫ c) ≫
          M.genericIso.hom = i := by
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
  have hcard : Fintype.card Θ = m := by
    simp [Θ, Fintype.card_ulift, Fintype.card_multiplicative, ZMod.card]
  have hnR : IsUnit (Fintype.card Θ : CommRingCat.of R) := by
    rw [hcard]
    exact hmR
  have : IsCyclic Θ := ⟨⟨s, fun t => Subgroup.mem_zpowers_iff.mp (hs t)⟩⟩
  -- The smooth closed fixed subgroup `C` of `M` and its relative identity component `N`.
  obtain ⟨C, c, hc, hccl, hCsm⟩ := cyclicFixedSubgroupSmooth (CommRingCat.of R) M.group Θ hnR θ
  have : Smooth C.X.hom := hCsm
  have : IsClosedImmersion c.hom.hom.left := hccl
  have : IsAffineHom C.X.hom := by
    have h : IsAffineHom (c.hom.hom.left ≫ M.group.X.hom) := inferInstance
    simpa only [Over.w] using h
  obtain ⟨N, n, hn, -, hNgc⟩ := RelativeIdentityComponent.smoothExistence _ C hCsm
  have : IsOpenImmersion n.hom.hom.left := hn.isOpenImmersion
  have : GeometricallyConnected N.X.hom := hNgc
  have hcA : (endomorphismFixedSubgroup f.hom).IsRepresentedBy c := by
    have h := (isFixedPointRepresentation_iff_endomorphismFixed θ c hs).mp hc
    rwa [hθs] at h
  -- The generic fibre of `C` represents the fixed points of `α`.
  have hrepK : IsFixedPointRepresentation (Φ.comp θ) (B.map c ≫ M.genericIso.hom) :=
    fixedPointRepresentation_baseChange b hc M.genericIso (fun t => by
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
  have : LocallyOfFiniteType (B.obj C).X.hom :=
    (inferInstance : LocallyOfFiniteType (pullback.snd C.X.hom b))
  have : IsClosedImmersion (B.map n).hom.hom.left :=
    isClosedImmersion_of_isOpenImmersion_of_field (B.map n)
  have : ConnectedSpace (B.obj N).X.left := connectedSpace_baseChange_of_geometricallyConnected N b
  have : Smooth (B.obj C).X.hom := (inferInstance : Smooth (pullback.snd C.X.hom b))
  have : IsAffineHom (B.obj C).X.hom := (inferInstance : IsAffineHom (pullback.snd C.X.hom b))
  obtain ⟨ψ, hψ⟩ := exists_iso_of_isOpenImmersion_of_connected (B.map n) (j' ≫ φ.hom)
  refine ⟨C, N, c, n, ψ, hcA, hn, ?_⟩
  rw [← hj'f, ← hφ, Functor.map_comp, ← Category.assoc j', ← hψ]
  simp only [Category.assoc]
  rfl

/-- In the spectrum of a local ring, an open set containing the image of the residue point
contains the image of every point. -/
private theorem range_subset_of_residue {B : Type u} [CommRing B] [IsLocalRing B] {X : Scheme.{u}}
    (g : Spec (CommRingCat.of B) ⟶ X) {V : Set X} (hV : IsOpen V)
    (h : Set.range (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)) ≫ g) ⊆ V) :
    Set.range g ⊆ V := by
  rintro _ ⟨x, rfl⟩
  have hq : Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))
      (IsLocalRing.closedPoint (IsLocalRing.ResidueField B)) = IsLocalRing.closedPoint B :=
    IsLocalRing.PrimeSpectrum.comap_residue B _
  have hmem : g (IsLocalRing.closedPoint B) ∈ V := by
    rw [← hq]
    exact h ⟨_, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint x).map g.continuous).mem_open hV hmem

/-- **Fixed integral points with trivial reduction.** In the setting of
`exists_neutralFixedComponent`, let `y` be a point of `M` with values in a local `R`-algebra `B`
which is fixed by the extension `f` of `α` and whose image in the residue field of `B` is the
identity. Then for every `R`-algebra map `g` from `B` to a `K`-algebra `L`, the generic point of
`G` with values in `L` given by `y` lies in the neutral fixed group `D`. -/
theorem exists_neutral_of_residue_eq_one {G : GroupScheme (Spec (CommRingCat.of K))}
    (M : IntegralModel R K G) [Smooth M.group.X.hom] (α : Aut G) (m : ℕ) (hm : 0 < m)
    (hmR : IsUnit (m : R)) (hαm : α ^ m = 1) (f : M.Hom M α.asIso.hom) (hf : IsIso f.hom)
    {D : GroupScheme (Spec (CommRingCat.of K))} (i : D ⟶ G) (hi : IsConnectedFixed α i)
    {B : Type u} [CommRing B] [IsLocalRing B] [Algebra R B]
    (y : Lie.AffinePoints M.group B) (hy : y ≫ f.hom.hom.hom = y)
    (hy1 : Lie.affineMap M.group (IsScalarTower.toAlgHom R B (IsLocalRing.ResidueField B)) y = 1)
    {L : Type u} [CommRing L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (g : B →ₐ[R] L) :
    ∃ d : D.affinePoints (CommAlgCat.of K L),
      M.genericModelPointEquiv L (D.affinePointsTarget i (CommAlgCat.of K L) d) =
        RingPoint.changeRing g y := by
  obtain ⟨C, N, c, n, ψ, hcA, hn, hψ⟩ :=
    exists_neutralFixedComponent M α m hm hmR hαm f hf i hi
  have : IsOpenImmersion n.hom.hom.left := hn.isOpenImmersion
  have hmono : Mono c.hom.hom := hcA.1
  -- `y` factors through the fixed subgroup `C`.
  have hyC : y ∈ (SubgroupFunctor.range c).carrier _ := by
    rw [hcA.2]
    exact (mem_endomorphismFixedSubgroup _ y).mpr hy
  obtain ⟨yC, hyC⟩ := SubgroupFunctor.mem_range.mp hyC
  -- The residue point of `yC` is the identity.
  let ρ := IsScalarTower.toAlgHom R B (IsLocalRing.ResidueField B)
  have h1 : Lie.affineMap C ρ yC = (1 : Lie.AffinePoints N (IsLocalRing.ResidueField B)) ≫
      n.hom.hom := by
    rw [Lie.one_comp_hom]
    apply (cancel_mono c.hom.hom).mp
    rw [Lie.one_comp_hom, ← hy1, ← hyC, Lie.affineMap_apply, Lie.affineMap_apply,
      Category.assoc]
  -- `yC` lands in the open subgroup `N`, since its closed point does.
  have hrange : Set.range yC.left ⊆ Set.range n.hom.hom.left := by
    refine range_subset_of_residue (B := B) yC.left (IsOpenImmersion.isOpen_range _) ?_
    have h2 := congrArg Over.Hom.left h1
    rw [Lie.affineMap_apply, Over.comp_left] at h2
    change Set.range (((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom ρ).op).left ≫
      yC.left) ⊆ _
    rw [h2, Over.comp_left]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩
  let yN := FiniteEtaleImage.liftOver n.hom.hom yC hrange
  have hyN : yN ≫ n.hom.hom = yC := FiniteEtaleImage.liftOver_fac n.hom.hom yC hrange
  -- The generic point.
  let b := Spec.algebraMap R K
  let B' := GroupScheme.baseChange b
  let w : (B'.obj N).affinePoints (CommAlgCat.of K L) :=
    ringPointBaseChangeEquiv R K L N.X (RingPoint.changeRing g yN)
  have hw : (RingPoint.changeRing g yN).left = w.left ≫ pullback.fst N.X.hom b := by
    have h := ringPointBaseChangeEquiv_symm_left R K L N.X
      (ringPointBaseChangeEquiv R K L N.X (RingPoint.changeRing g yN))
    rwa [Equiv.symm_apply_apply] at h
  have hi' : ψ.inv.hom.hom ≫ i.hom.hom =
      (B'.map (n ≫ c)).hom.hom ≫ M.genericIso.hom.hom.hom := by
    rw [← hψ, Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.id_comp]
  have hpull : (B'.map (n ≫ c)).hom.hom.left ≫ pullback.fst M.group.X.hom b =
      pullback.fst N.X.hom b ≫ (n ≫ c).hom.hom.left := by
    change ((Over.pullback b).map (n ≫ c).hom.hom).left ≫ _ = _
    simp only [Over.pullback_map_left, pullback.lift_fst]
  have hgen : M.genericIso.hom.hom.hom.left ≫ M.genericIso.inv.hom.hom.left = 𝟙 _ := by
    rw [← Over.comp_left, ← Grp.comp_hom_hom, Iso.hom_inv_id]
    rfl
  have hfinal : Lie.affineMap N g yN ≫ (n ≫ c).hom.hom = Lie.affineMap M.group g y := by
    rw [Grp.comp_hom_hom, Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc,
      ← Category.assoc yN, hyN, hyC]
  refine ⟨w ≫ ψ.inv.hom.hom, ?_⟩
  have hdi : (w ≫ ψ.inv.hom.hom) ≫ i.hom.hom =
      w ≫ (B'.map (n ≫ c)).hom.hom ≫ M.genericIso.hom.hom.hom := by
    rw [Category.assoc, hi']
  apply RingPoint.ext
  rw [IntegralModel.genericModelPointEquiv_left, affinePointsTarget_apply, hdi]
  have hcalc : ((w ≫ (B'.map (n ≫ c)).hom.hom ≫ M.genericIso.hom.hom.hom).left ≫
      M.genericIso.inv.hom.hom.left) ≫ pullback.fst M.group.X.hom b =
      w.left ≫ ((B'.map (n ≫ c)).hom.hom.left ≫ pullback.fst M.group.X.hom b) := by
    rw [Over.comp_left, Over.comp_left]
    have e : (w.left ≫ (B'.map (n ≫ c)).hom.hom.left ≫ M.genericIso.hom.hom.hom.left) ≫
        M.genericIso.inv.hom.hom.left = w.left ≫ (B'.map (n ≫ c)).hom.hom.left := by
      rw [Category.assoc, Category.assoc, hgen, Category.comp_id]
    rw [e]
    exact Category.assoc _ _ _
  refine hcalc.trans ?_
  rw [hpull]
  have h3 : (w.left ≫ pullback.fst N.X.hom b) ≫ (n ≫ c).hom.hom.left =
      (RingPoint.changeRing g y).left := by
    rw [← hw]
    exact congrArg Over.Hom.left hfinal
  exact (Category.assoc _ _ _).symm.trans h3

end Model

end Langlands.Endoscopy.Weighted
