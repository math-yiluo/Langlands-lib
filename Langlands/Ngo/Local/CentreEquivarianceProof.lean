import Langlands.Ngo.Local.CentreEquivariance
import Langlands.Ngo.Local.CentreCokernelProof
import Langlands.Ngo.Local.TameTransportProof

/-! # Proof of equivariance of the geometric centre sequence -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Representation Multiplicative

universe u u' v t t' r

section

variable {K K' M N : Type v} [Field K] [Field K'] [AddCommGroup M] [AddCommGroup N]
  (F : K →+* K')

private theorem diagonalPoint_baseChange (χ : Multiplicative M →* Kˣ) :
    PrimeSpectrum.comap (AddMonoidAlgebra.mapRingHom M F)
      (diagonalPoint ((Units.map F.toMonoidHom).comp χ)) = diagonalPoint χ := by
  let ev {k : Type v} [Field k] (ψ : Multiplicative M →* kˣ) :=
    (AddMonoidAlgebra.lift k k M ((Units.coeHom k).comp ψ)).toRingHom
  have he : (ev ((Units.map F.toMonoidHom).comp χ)).comp (AddMonoidAlgebra.mapRingHom M F) =
      F.comp (ev χ) := by
    apply AddMonoidAlgebra.ringHom_ext <;> intro a <;>
      simp [ev, AddMonoidAlgebra.mapRingHom_single]
  apply PrimeSpectrum.ext
  change RingHom.ker ((ev _).comp (AddMonoidAlgebra.mapRingHom M F)) = RingHom.ker (ev χ)
  rw [he, RingHom.ker_comp_of_injective _ F.injective]

variable [IsAlgClosed K]

open Polynomial in
private theorem diagonalComponent_lift (χ : DiagonalComponents K' M) :
    ∃ ψ : Multiplicative M →* Kˣ,
      diagonalComponentProjection K' M ((Units.map F.toMonoidHom).comp ψ) = χ := by
  have lift (x : Multiplicative (Submodule.torsion ℤ M)) :
      ∃ y : Kˣ, Units.map F.toMonoidHom y = χ x := by
    have ht := x.toAdd.property
    change x.toAdd.val ∈ (Submodule.torsion ℤ M).toAddSubgroup at ht
    rw [Submodule.torsion_int, AddCommGroup.mem_torsion] at ht
    obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    have hx : x ^ n = 1 := toAdd.injective (Subtype.ext h)
    have hχ : (χ x).val ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hx, map_one]
      rfl
    have hr : (χ x).val ∈ F.range := by
      apply (IsAlgClosed.splits _).mem_range_of_isRoot (X_pow_sub_C_ne_zero hn (1 : K))
      simp [IsRoot, hχ]
    obtain ⟨y, hy⟩ := hr
    have hy0 : y ≠ 0 := by
      intro h0
      exact (χ x).ne_zero (hy.symm.trans (h0 ▸ map_zero F))
    exact ⟨Units.mk0 y hy0, Units.ext hy⟩
  choose g hg using lift
  have hi : Function.Injective (Units.map F.toMonoidHom) := Units.map_injective F.injective
  let ψ₀ : DiagonalComponents K M :=
    { toFun := g
      map_one' := hi (by rw [hg, map_one, map_one])
      map_mul' := fun x y => hi (by rw [hg, map_mul, map_mul, hg, hg]) }
  obtain ⟨ψ, hψ⟩ := diagonalComponentProjection_surjective ψ₀
  refine ⟨ψ, MonoidHom.ext fun x => ?_⟩
  change Units.map F.toMonoidHom (diagonalComponentProjection K M ψ x) = _
  rw [hψ]
  exact hg x

/-- On geometric components, comapping along a lattice map after extension of
the base field agrees with applying the field map to the torsion characters
of the component over the original field and precomposing with the lattice map. -/
theorem diagonalComponents_baseChange [IsAlgClosed K'] [Module.Finite ℤ M] (b : N →+ M)
    (e : ConnectedComponents (PrimeSpectrum (AddMonoidAlgebra K M)) ≃ DiagonalComponents K M)
    (e' : ConnectedComponents (PrimeSpectrum (AddMonoidAlgebra K' N)) ≃ DiagonalComponents K' N)
    (he : ∀ χ, e (diagonalPoint χ) = diagonalComponentProjection K M χ)
    (he' : ∀ χ, e' (diagonalPoint χ) = diagonalComponentProjection K' N χ)
    (p : PrimeSpectrum (AddMonoidAlgebra K' M)) :
    e' (PrimeSpectrum.comap (AddMonoidAlgebra.mapDomainRingHom K' b) p) =
      mapDiagonalComponents F b (e (PrimeSpectrum.comap (AddMonoidAlgebra.mapRingHom M F) p)) := by
  obtain ⟨χ, hχ⟩ := diagonalPoint_component_surjective (ConnectedComponents.mk p)
  obtain ⟨ψ, hψ⟩ := diagonalComponent_lift F (diagonalComponentProjection K' M χ)
  have h := ConnectedComponents.coe_eq_coe'.mp ((diagonalPoint_component_eq _ _).mpr hψ |>.trans hχ)
  have hb := (PrimeSpectrum.continuous_comap
    (AddMonoidAlgebra.mapDomainRingHom K' b)).mapsTo_connectedComponent _ h
  have hF := (PrimeSpectrum.continuous_comap
    (AddMonoidAlgebra.mapRingHom M F)).mapsTo_connectedComponent _ h
  rw [← ConnectedComponents.coe_eq_coe'.mpr hb, ← ConnectedComponents.coe_eq_coe'.mpr hF,
    diagonalPoint_comap, diagonalPoint_baseChange, he', he]
  rfl

end

open CategoryTheory Langlands.GroupScheme.Diagonalizable

private theorem descend {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (p : X →+ Y) (hp : Function.Surjective p) (f : X →+ Z)
    (h : ∀ x, p x = 0 → f x = 0) :
    ∃ g : Y →+ Z, ∀ x, g (p x) = f x := by
  let q : {g : X →+ Z // p.ker ≤ g.ker} := ⟨f, fun x hx => h x hx⟩
  exact ⟨p.liftOfSurjective hp q, fun x => p.liftOfRightInverse_comp_apply _ _ q x⟩

section

variable (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] {w : I →* D.datum.weylGroup}
  {s : D.datum.weylGroup} (hs : Subgroup.zpowers s = w.range)
  {K : Type v} [Field K] {ζ : Kˣ} {n : ℕ} [NeZero n]
  (hn : s ^ n = 1) (hζ : IsPrimitiveRoot (ζ : K) n)
  {j : CentreTorsionEquiv D w K} (hj : IsCentreTorsion D w s n ζ j)

omit [NeZero n] in
private theorem torsion_unique {j' : CentreTorsionEquiv D w K}
    (h : IsCentreTorsion D w s n ζ j) (h' : IsCentreTorsion D w s n ζ j') : j = j' := by
  suffices j.symm = j'.symm from congrArg MulEquiv.symm this
  apply MulEquiv.ext
  intro a
  apply MonoidHom.ext
  intro b
  obtain ⟨y, hy⟩ := Coinvariants.mk_surjective (cocharacterRep D w) a.toAdd.val
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective (characterRep D w) b.toAdd.val
  have ty : Coinvariants.mk (cocharacterRep D w) y ∈ Submodule.torsion ℤ _ :=
    hy.symm ▸ a.toAdd.property
  have tx : Coinvariants.mk (characterRep D w) x ∈ Submodule.torsion ℤ _ :=
    hx.symm ▸ b.toAdd.property
  rw [show a = ofAdd ⟨_, ty⟩ from toAdd.injective (Subtype.ext hy.symm),
    show b = ofAdd ⟨_, tx⟩ from toAdd.injective (Subtype.ext hx.symm)]
  exact (h y x ty tx).trans (h' y x ty tx).symm

variable [IsAlgClosed K]

include hs hn hζ in
theorem existsUnique_centreTorsion : ∃! j, IsCentreTorsion D w s n ζ j := by
  obtain ⟨e, ⟨he, _⟩, _⟩ := (cyclicCentreImage D w s hs).2.2 n hn ζ hζ
  exact ⟨e.symm, he, fun _ h => torsion_unique D h (j' := e.symm) he⟩

include hs hn hζ hj in
theorem centreTorsion_ker (m : (cocharacterRep D w).Coinvariants) :
    (coinvariantMap D w).toAddMonoidHom.rangeRestrict m = 0 ↔
      ∃ z, (centreToCoinvariants D w j z).toAdd = m := by
  obtain ⟨e, ⟨he, hker⟩, _⟩ := (cyclicCentreImage D w s hs).2.2 n hn ζ hζ
  have eq := torsion_unique D hj (j' := e.symm) he
  rw [eq, Subtype.ext_iff]
  change coinvariantMap D w m = 0 ↔ _
  rw [hker]
  constructor
  · rintro ⟨hm, z, hz⟩
    refine ⟨z, ?_⟩
    have h : centreToFixed D w K z = e (ofAdd ⟨m, hm⟩) := hz
    change (e.symm (centreToFixed D w K z)).toAdd.val = m
    rw [h, e.symm_apply_apply]
    rfl
  · rintro ⟨z, rfl⟩
    exact ⟨(e.symm (centreToFixed D w K z)).toAdd.property, z,
      (e.apply_symm_apply (centreToFixed D w K z)).symm⟩

end

section

variable (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] {w : I →* D.datum.weylGroup}
  {s : D.datum.weylGroup} (hs : Subgroup.zpowers s = w.range)
  (E : BasedDatum.{u',v,v}) {I' : Type t'} [Group I'] {w' : I' →* E.datum.weylGroup}
  {s' : E.datum.weylGroup} (hs' : Subgroup.zpowers s' = w'.range)
  {K K' : Type v} [Field K] [Field K'] (F : K →+* K') {ζ : Kˣ} {n a : ℕ} [NeZero n]
  (hn : s ^ n = 1) (hn' : s' ^ n = 1) (hζ : IsPrimitiveRoot (ζ : K) n) (ha : a.Coprime n)
  {b : E.X →ₗ[ℤ] D.X} {d : D.Y →ₗ[ℤ] E.Y}
  (hb : ∀ x, b (s'.val.weightMap x) = (s.val.weightMap ^ a) (b x))
  (hd : ∀ y x, E.datum.toLinearMap x (d y) = D.datum.toLinearMap (b x) y)

include hs hs' hb in
private theorem character_map :
    ∃ B : (characterRep E w').Coinvariants →+ (characterRep D w).Coinvariants,
      ∀ x, B (Coinvariants.mk (characterRep E w') x) = Coinvariants.mk (characterRep D w) (b x) := by
  apply descend (Coinvariants.mk (characterRep E w')).toAddMonoidHom
    (Coinvariants.mk_surjective _) ((Coinvariants.mk (characterRep D w)).comp b).toAddMonoidHom
  intro x hx
  obtain ⟨y, rfl⟩ := (mk_character_zero E hs' x).mp hx
  change Coinvariants.mk (characterRep D w) (b (s'.val.weightMap y - y)) = 0
  rw [map_sub, hb, map_sub, sub_eq_zero]
  obtain ⟨i, hi⟩ : s ∈ w.range := hs ▸ Subgroup.mem_zpowers s
  suffices (s.val.weightMap ^ a) = characterRep D w (i ^ a) by
    rw [this, Coinvariants.mk_self_apply]
  rw [map_pow]
  change s.val.weightMap ^ a = (w i).val.weightMap ^ a
  rw [hi]

include hn hζ ha hb hd F in
private theorem weight_map (x : E.X) (y : D.Y) :
    (Units.map F.toMonoidHom ζ ^ a) ^ E.datum.toLinearMap (cyclicWeight s'.val.weightMap n x) (d y) =
      Units.map F.toMonoidHom (ζ ^ D.datum.toLinearMap (cyclicWeight s.val.weightMap n (b x)) y) := by
  rw [hd, map_zpow]
  have hp : Units.map F.toMonoidHom ζ ^ n = 1 := by
    rw [← map_pow, show ζ ^ n = 1 from Units.ext hζ.pow_eq_one, map_one]
  exact (cyclic_transport (weyl_weightMap_pow_one D hn) (NeZero.pos n) ha hb x).2
    (Units.map F.toMonoidHom ζ) hp (D.datum.flip.toPerfPair y)

include hs hs' hn hn' hζ ha hb hd F in
private theorem cocharacter_map :
    ∃ M : (cocharacterRep D w).Coinvariants →+ (cocharacterRep E w').Coinvariants,
      ∀ y, M (Coinvariants.mk (cocharacterRep D w) y) = Coinvariants.mk (cocharacterRep E w') (d y) := by
  apply descend (Coinvariants.mk (cocharacterRep D w)).toAddMonoidHom
    (Coinvariants.mk_surjective _) ((Coinvariants.mk (cocharacterRep E w')).comp d).toAddMonoidHom
  intro y hy
  obtain ⟨hv, hw⟩ := (cocharacter_zero_iff D hs hn hζ y).mp hy
  have hζ' : IsPrimitiveRoot ((Units.map F.toMonoidHom ζ ^ a : K'ˣ) : K') n :=
    (hζ.map_of_injective F.injective).pow_of_coprime a ha
  apply (cocharacter_zero_iff E hs' hn' hζ' (d y)).mpr
  constructor
  · intro x
    rw [hd, (cyclic_transport.{v,v,v} (weyl_weightMap_pow_one D hn) (NeZero.pos n) ha hb x).1]
    exact hv _
  · intro x hx
    have hx' : cyclicSum s.val.weightMap n (b x) = 0 := by
      rw [← (cyclic_transport.{v,v,v} (weyl_weightMap_pow_one D hn) (NeZero.pos n) ha hb x).1,
        hx, map_zero]
    rw [weight_map D E F hn hζ ha hb hd, hw _ hx', map_one]

private theorem torsion_map {X Y : Type v} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y)
    {x : X} (hx : x ∈ Submodule.torsion ℤ X) : f x ∈ Submodule.torsion ℤ Y := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ?_⟩
  change a.val • f x = 0
  rw [← map_zsmul, show a.val • x = 0 from ha, map_zero]

variable {B : (characterRep E w').Coinvariants →+ (characterRep D w).Coinvariants}
  (hB : ∀ x, B (Coinvariants.mk (characterRep E w') x) = Coinvariants.mk (characterRep D w) (b x))
  {M : (cocharacterRep D w).Coinvariants →+ (cocharacterRep E w').Coinvariants}
  (hM : ∀ y, M (Coinvariants.mk (cocharacterRep D w) y) = Coinvariants.mk (cocharacterRep E w') (d y))
  {j : CentreTorsionEquiv D w K} (hj : IsCentreTorsion D w s n ζ j)
  {j' : CentreTorsionEquiv E w' K'}
  (hj' : IsCentreTorsion E w' s' n (Units.map F.toMonoidHom ζ ^ a) j')

include hn hζ ha hb hd hB hM hj hj' in
private theorem torsion_square (χ : DiagonalComponents K (characterRep D w).Coinvariants) :
    (j' (mapDiagonalComponents F B χ)).toAdd.val = M (j χ).toAdd.val := by
  obtain ⟨y, hy⟩ := Coinvariants.mk_surjective (cocharacterRep D w) (j χ).toAdd.val
  have ty : Coinvariants.mk (cocharacterRep D w) y ∈ Submodule.torsion ℤ _ :=
    hy.symm ▸ (j χ).toAdd.property
  have ty' : Coinvariants.mk (cocharacterRep E w') (d y) ∈ Submodule.torsion ℤ _ :=
    hM y ▸ torsion_map M ty
  have ey : ofAdd (⟨_, ty⟩ : Submodule.torsion ℤ _) = j χ := toAdd.injective (Subtype.ext hy)
  suffices mapDiagonalComponents F B χ = j'.symm (ofAdd ⟨_, ty'⟩) by
    rw [this, j'.apply_symm_apply, ← hy, hM]
    rfl
  apply MonoidHom.ext
  intro c
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective (characterRep E w') c.toAdd.val
  have tx : Coinvariants.mk (characterRep E w') x ∈ Submodule.torsion ℤ _ :=
    hx.symm ▸ c.toAdd.property
  have tx' : Coinvariants.mk (characterRep D w) (b x) ∈ Submodule.torsion ℤ _ :=
    hB x ▸ torsion_map B tx
  have ex : ofAdd (⟨_, torsion_map B tx⟩ : Submodule.torsion ℤ _) = ofAdd ⟨_, tx'⟩ :=
    toAdd.injective (Subtype.ext (hB x))
  rw [show c = ofAdd ⟨_, tx⟩ from toAdd.injective (Subtype.ext hx.symm), hj' _ _ ty' tx]
  change Units.map F.toMonoidHom (χ (ofAdd ⟨_, torsion_map B tx⟩)) = _
  have e := hj y (b x) ty tx'
  rw [ey, j.symm_apply_apply] at e
  rw [ex, e, weight_map D E F hn hζ ha hb hd]

omit [NeZero n] in
private theorem fixed_square (F : K →+* K')
    {B : (characterRep E w').Coinvariants →+ (characterRep D w).Coinvariants}
    {Z : (E.X ⧸ Q E) →+ (D.X ⧸ Q D)}
    (h : ∀ x, Z (restrictCentre E w' x) = restrictCentre D w (B x))
    (z : DiagonalComponents K (D.X ⧸ Q D)) :
    centreToFixed E w' K' (mapDiagonalComponents F Z z) =
      mapDiagonalComponents F B (centreToFixed D w K z) := by
  apply MonoidHom.ext
  intro c
  apply congrArg (Units.map F.toMonoidHom)
  apply congrArg z
  exact toAdd.injective (Subtype.ext (h c.toAdd.val))

end

private theorem dual_square {X Y Z T : Type v} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [AddCommGroup T] (A : CommRingCat.{v})
    (P : Z →+ T) (q : X →+ Z) (q' : Y →+ T) (M : X →+ Y)
    (h : ∀ x, P (q x) = q' (M x)) :
    restrictMap A P ≫ restrictMap A q = restrictMap A q' ≫ restrictMap A M := by
  rw [restrictMap_comp, restrictMap_comp]
  exact congrArg (restrictMap A) (AddMonoidHom.ext h)

theorem centreEquivariance : CentreEquivarianceStatement.{u,u',v,t,t',r} := by
  intro D I _ w s hs K _ _ ζ
  refine ⟨fun _ _ hn hζ => existsUnique_centreTorsion D hs hn hζ, ?_, ?_⟩
  · intro L _ _ _ _ _ c σ n hζ hσ hn j
    let _ : NeZero n := ⟨Module.finrank_pos.ne'⟩
    constructor
    · intro hj f hf
      exact tameFixed_class D hζ hs hn hf j.symm hj
    · intro h
      obtain ⟨f, hf, _⟩ := existsUnique_tameQuotient D hζ hσ hs hn
      obtain ⟨j₀, hj₀, _⟩ := existsUnique_centreTorsion D hs hn hζ
      suffices j = j₀ by rwa [this]
      apply MulEquiv.ext
      intro c'
      obtain ⟨χ, rfl⟩ := diagonalComponentProjection_surjective c'
      exact toAdd.injective (Subtype.ext (congrArg toAdd
        ((h f hf χ).trans (tameFixed_class D hζ hs hn hf j₀.symm hj₀ χ).symm)))
  intro E I' _ w' s' hs' K' _ _ F n a _ hn hn' hζ ha b d hb hd hQ j j' hj hj'
  obtain ⟨B, hB⟩ := character_map D hs E hs' hb
  obtain ⟨M, hM⟩ := cocharacter_map D hs E hs' F hn hn' hζ ha hb hd
  let Z := ((Q E).mapQ (Q D) b hQ).toAddMonoidHom
  have hZ (x : E.X) : Z ((Q E).mkQ x) = (Q D).mkQ (b x) := rfl
  have hz (x : (characterRep E w').Coinvariants) :
      Z (restrictCentre E w' x) = restrictCentre D w (B x) := by
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (characterRep E w') x
    rw [hB]
    exact hZ x
  have hT := torsion_square D E F hn hζ ha hb hd hB hM hj hj'
  have hC (z : DiagonalComponents K (D.X ⧸ Q D)) :
      (centreToCoinvariants E w' j' (mapDiagonalComponents F Z z)).toAdd =
        M (centreToCoinvariants D w j z).toAdd := by
    change (j' (centreToFixed E w' K' (mapDiagonalComponents F Z z))).toAdd.val = _
    rw [fixed_square D E F hz]
    exact hT _
  have hζ' : IsPrimitiveRoot ((Units.map F.toMonoidHom ζ ^ a : K'ˣ) : K') n :=
    (hζ.map_of_injective F.injective).pow_of_coprime a ha
  let q := (coinvariantMap D w).toAddMonoidHom.rangeRestrict
  let q' := (coinvariantMap E w').toAddMonoidHom.rangeRestrict
  have hk (m) (hm : q m = 0) : (q'.comp M) m = 0 := by
    obtain ⟨z, rfl⟩ := (centreTorsion_ker D hs hn hζ hj m).mp hm
    exact (centreTorsion_ker E hs' hn' hζ' hj' _).mpr ⟨_, hC z⟩
  obtain ⟨P, hP⟩ := descend q (AddMonoidHom.rangeRestrict_surjective _) (q'.comp M) hk
  have hp (y : D.Y) : P (auxiliaryProjection D w y) = auxiliaryProjection E w' (d y) :=
    (hP (Coinvariants.mk (cocharacterRep D w) y)).trans (congrArg q' (hM y))
  refine ⟨B, Z, M, P, hB, hZ, hM, hT, hC, hP, hp, ?_⟩
  intro A
  exact ⟨dual_square A P q q' M hP,
    dual_square A P (auxiliaryProjection D w) (auxiliaryProjection E w') d.toAddMonoidHom hp⟩

end Langlands.Ngo.Local
