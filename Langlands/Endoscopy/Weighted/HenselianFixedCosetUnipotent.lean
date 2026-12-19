import Langlands.Endoscopy.Weighted.HenselianFixedCoset
import Langlands.Endoscopy.Weighted.FixedNeutralPoints
import Langlands.GroupScheme.Dynamic.IntegralLimit
import Langlands.GroupScheme.Dynamic.IntegralWeightFiltration
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.IntegralModel.CocharacterConjugationAction
import Langlands.GroupScheme.AffineCoordinatesFiniteType

/-! # Fixed cosets over strictly Henselian rings: the unipotent case -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))}

/-- An integral point of `U_M(χ)` is a point of `U_G(λ)`, for `λ` the generic fibre of `χ`. -/
theorem integralPointMap_mem_unipotent (M : IntegralModel R K G)
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group) {x : M.integralSections}
    (hx : x ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _))) :
    M.integralPointMap x ∈ (Dynamic.unipotent
      (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom)).carrier
        (Over.mk (𝟙 _)) := by
  let b := Spec.algebraMap R K
  let a : Over.mk b ⟶ Over.mk (𝟙 (Spec (CommRingCat.of R))) := Over.homMk b (by simp)
  let I : Over.mk b ≅ (Over.map b).obj (Over.mk (𝟙 (Spec (CommRingCat.of K)))) :=
    Over.isoMk (Iso.refl _) (by simp)
  let xK := baseChangeSectionHom b M.group x
  have hxK : I.hom ≫ baseChangePointsEquiv b M.group _ xK = a ≫ x :=
    MulEquiv.apply_symm_apply (baseChangeBasePointsEquiv b M.group) _
  have h1 : xK ∈ (Dynamic.unipotent (Dynamic.baseChangeCocharacter b χ)).carrier
      (Over.mk (𝟙 _)) := by
    rw [Dynamic.unipotent_baseChange, SubgroupFunctor.mem_baseChange]
    have h : baseChangePointsEquiv b M.group _ xK = (I.inv ≫ a) ≫ x := by
      rw [Category.assoc, ← hxK, Iso.inv_hom_id_assoc]
    rw [h]
    exact (Dynamic.unipotent χ).comp_mem _ hx
  exact Dynamic.unipotent_le_comap _ M.genericIso.hom _ h1

/-- Conversely, an integral point whose generic point lies in `U_G(λ)` lies in `U_M(χ)`: the
orbit map of an integral point extends over `𝔸¹_R` as soon as it extends over `𝔸¹_K`. -/
theorem mem_unipotent_of_integralPointMap (M : IntegralModel R K G)
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group) {x : M.integralSections}
    (hx : M.integralPointMap x ∈ (Dynamic.unipotent
      (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom)).carrier
        (Over.mk (𝟙 _))) :
    x ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) := by
  let b := Spec.algebraMap R K
  let a : Over.mk b ⟶ Over.mk (𝟙 (Spec (CommRingCat.of R))) := Over.homMk b (by simp)
  let xK := baseChangeSectionHom b M.group x
  have h1 : Dynamic.HasLimit (Dynamic.baseChangeCocharacter b χ) xK 1 := by
    have h := ((Dynamic.mem_unipotent _).1 hx).comp_hom _ M.genericIso.inv
    have hχ : (Dynamic.baseChangeCocharacter b χ ≫ M.genericIso.hom) ≫ M.genericIso.inv =
        Dynamic.baseChangeCocharacter b χ := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hx' : M.integralPointMap x ≫ M.genericIso.inv.hom.hom = xK := by
      change (xK ≫ M.genericIso.hom.hom.hom) ≫ M.genericIso.inv.hom.hom = xK
      rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom,
        Category.comp_id]
    rw [hχ, hx', MonObj.one_comp] at h
    exact h
  let i : Over.mk b ⟶ (Over.map b).obj (Over.mk (𝟙 (Spec (CommRingCat.of K)))) :=
    (Over.isoMk (Iso.refl _) (by simp) :
      Over.mk b ≅ (Over.map b).obj (Over.mk (𝟙 (Spec (CommRingCat.of K))))).hom
  have h3 : Dynamic.HasLimit χ (baseChangeBasePointsEquiv b M.group xK)
      (baseChangeBasePointsEquiv b M.group 1) :=
    ((Dynamic.hasLimit_baseChange_iff b χ xK 1).mp h1).comp χ i
  have hxK : baseChangeBasePointsEquiv b M.group xK = a ≫ x :=
    MulEquiv.apply_symm_apply _ _
  rw [hxK] at h3
  obtain ⟨eK, heK, hlK⟩ := h3
  obtain ⟨e, he⟩ := AffineLine.exists_extension_of_injective
    (CommRingCat.ofHom (algebraMap R K)) (IsFractionRing.injective R K) M.group.X
    (Dynamic.orbit χ x) eK (heK.trans (Dynamic.whiskerRight_orbit χ a x).symm)
  have hR : Dynamic.HasLimit χ x (Dynamic.evalZero e) := ⟨e, he, rfl⟩
  have hsec : baseChangeSectionHom b M.group (Dynamic.evalZero e) = 1 := by
    apply (baseChangeBasePointsEquiv b M.group).injective
    have hb : baseChangeBasePointsEquiv b M.group
        (baseChangeSectionHom b M.group (Dynamic.evalZero e)) = a ≫ Dynamic.evalZero e :=
      MulEquiv.apply_symm_apply _ _
    rw [hb]
    exact (hR.comp χ a).unique χ ⟨eK, heK, hlK⟩
  have hev : Dynamic.evalZero e = 1 := by
    apply M.integralPointMap_injective
    rw [map_one]
    change rationalPoints.map M.genericIso.hom (baseChangeSectionHom b M.group _) = 1
    rw [hsec, map_one]
  rw [Dynamic.mem_unipotent, ← hev]
  exact hR

/-- A cocharacter `χ` of the model whose generic fibre `λ` is fixed by `α` is fixed by every
integral extension of `α`: the model is flat and separated, so two homomorphisms out of the
flat group `𝔾_{m,R}` agreeing generically agree. -/
theorem comp_hom_eq_of_generic (M : IntegralModel R K G) {α : G ⟶ G} (f : M.Hom M α)
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)
    {lam : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G}
    (hlam : Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom = lam)
    (hα : lam ≫ α = lam) : χ ≫ f.hom = χ := by
  let b := Spec.algebraMap R K
  have h : Dynamic.baseChangeCocharacter b (χ ≫ f.hom) = Dynamic.baseChangeCocharacter b χ := by
    have hc : Dynamic.baseChangeCocharacter b (χ ≫ f.hom) =
        Dynamic.baseChangeCocharacter b χ ≫ (GroupScheme.baseChange b).map f.hom := by
      simp only [Dynamic.baseChangeCocharacter, Functor.map_comp, Category.assoc]
    rw [← cancel_mono M.genericIso.hom, hc, Category.assoc, f.generic_comm, ← Category.assoc,
      hlam, hα]
  have hK : (GroupScheme.baseChange b).map (χ ≫ f.hom) = (GroupScheme.baseChange b).map χ := by
    rw [← cancel_epi (Gm.baseChangeIso b).inv]
    exact h
  have : Flat (Gm (Spec (CommRingCat.of R))).toGrp.X.hom := (multiplicative R K).flat
  apply Grp.hom_ext
  apply hom_ext_of_genericPoints (K := K)
  intro T' x
  let adj := Over.mapPullbackAdj b
  obtain ⟨x', rfl⟩ := (adj.homEquiv _ _).symm.surjective x
  rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm]
  congr 2
  exact congrArg (fun k => k.hom.hom) hK

end Langlands.GroupScheme.IntegralModel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupTheory.FilteredCyclicCocycle

/-- Let `λ` be a cocharacter of `G` fixed by `α`. An `α`-fixed point `w` of `U_G(λ)(K)` lies in
`D(K)`: the orbit map `t ↦ λ(t) w λ(t)⁻¹` extends to an `α`-fixed morphism `𝔸¹ ⟶ G` with value
`1` at `0` and `w` at `1`, and `𝔸¹` is connected. -/
theorem IsConnectedFixed.exists_eq_of_mem_unipotent {K : Type u} [Field K] [CharZero K]
    {G D : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {α : Aut G} {i : D ⟶ G} (hi : IsConnectedFixed α i)
    {lam : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G} (hαlam : lam ≫ α.asIso.hom = lam)
    {w : rationalPoints G} (hw : w ∈ (Dynamic.unipotent lam).carrier (Over.mk (𝟙 _)))
    (hwα : rationalPoints.map α.asIso.hom w = w) :
    ∃ d : rationalPoints D, rationalPoints.map i d = w := by
  obtain ⟨e, he, he0⟩ := (Dynamic.mem_unipotent lam).1 hw
  let S := Spec (CommRingCat.of K)
  let P := AffineLine.scheme S
  have : ConnectedSpace P.left := (inferInstance : ConnectedSpace 𝔸(PUnit; S))
  let j : P ⟶ Over.mk (𝟙 S) ⊗ P := lift (toUnit P) (𝟙 P)
  have heα : e ≫ α.asIso.hom.hom.hom = e := by
    have h1 := he.comp_hom lam α.asIso.hom
    have h2 : w ≫ α.asIso.hom.hom.hom = w := by
      rw [← rationalPoints.map_apply]
      exact hwα
    rw [hαlam, h2] at h1
    exact h1.unique lam he
  have hpt : ∀ p : 𝟙_ (Over S) ⟶ P, p ≫ j = lift (𝟙 _) p := by
    intro p
    rw [comp_lift, Category.comp_id]
    congr 1
    exact toUnit_unique _ _
  have h0 : AffineLine.zeroSection S ≫ j ≫ e = η[G.X] := by
    rw [← Category.assoc, hpt]
    have h0' : lift (𝟙 _) (AffineLine.zeroSection S) =
        lift (𝟙 (Over.mk (𝟙 S))) (toUnit (Over.mk (𝟙 S)) ≫ AffineLine.zeroSection S) := by
      congr 1
    rw [h0']
    change Dynamic.evalZero e = _
    rw [he0]
    change toUnit _ ≫ η[G.X] = η[G.X]
    rw [toUnit_unit, Category.id_comp]
  obtain ⟨d, hd⟩ := hi.exists_eq_of_connected (P := P) (j ≫ e)
    (by rw [Category.assoc, heα]) (AffineLine.zeroSection S) h0
    ((1 : 𝟙_ (Over S) ⟶ (Gm S).X) ≫ AffineLine.unitInclusion S)
  refine ⟨d, hd.trans ?_⟩
  rw [← Category.assoc, hpt]
  exact he.evalOne lam

/-- **The unipotent case of the fixed-coset assertion** over a strictly Henselian Noetherian
valuation ring. -/
theorem henselianFixedCosetUnipotent : HenselianFixedCosetUnipotentStatement.{u} := by
  intro R K _ _ _ _ _ _ _ _ _ _ G hG M hM α m hm0 hmR hαm hf D i hi χ lam hlam hαlam u hu huα
  obtain ⟨f, -⟩ := hf
  let σ : rationalPoints G →* rationalPoints G := rationalPoints.map α.asIso.hom
  have hσpow : ∀ (n : ℕ) (x : rationalPoints G),
      (⇑σ)^[n] x = rationalPoints.map (α ^ n).asIso.hom x := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [pow_zero, Function.iterate_zero_apply, rationalPoints.map_apply, Aut.one_asIso,
        Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply, ih, pow_succ, Aut.mul_asIso, Iso.trans_hom]
      simp only [σ, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hσm : ∀ x, (⇑σ)^[m] x = x := by
    intro x
    rw [hσpow, hαm, rationalPoints.map_apply, Aut.one_asIso, Iso.refl_hom, Grp.id_hom_hom,
      Category.comp_id]
  -- The cocycle `a = u⁻¹ α(u)` lies in `U_G(λ)(K) ∩ M(R)`.
  have hσU : ∀ x ∈ (Dynamic.unipotent lam).carrier (Over.mk (𝟙 _)),
      σ x ∈ (Dynamic.unipotent lam).carrier (Over.mk (𝟙 _)) := by
    intro x hx
    have h := Dynamic.unipotent_le_comap lam α.asIso.hom _ hx
    rw [SubgroupFunctor.mem_comap, hαlam] at h
    exact h
  have haU : u⁻¹ * σ u ∈ (Dynamic.unipotent lam).carrier (Over.mk (𝟙 _)) :=
    mul_mem (inv_mem hu) (hσU u hu)
  obtain ⟨aR, haR⟩ := huα
  have haRU : aR ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) := by
    apply M.mem_unipotent_of_integralPointMap χ
    rw [haR, hlam]
    exact haU
  have hχf : χ ≫ f.hom = χ := IntegralModel.comp_hom_eq_of_generic M f χ hlam hαlam
  -- Coordinates of the model.
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  have : Smooth M.group.X.hom := hM.smooth
  have := AffineCoordinates.algebraFiniteType M.group
  let E := AffineCoordinates.groupSchemeIso M.group
  let φ := E.hom ≫ f.hom ≫ E.inv
  let χ' := χ ≫ E.inv
  have hχ' : χ' ≫ φ = χ' := by
    simp only [χ', φ, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc χ f.hom, hχf]
  let pt := M.integralPointMap.comp (rationalPoints.map E.hom)
  have hE : ∀ x, rationalPoints.map E.inv (rationalPoints.map E.hom x) = x := by
    intro x
    rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  have hE' : ∀ x, rationalPoints.map E.hom (rationalPoints.map E.inv x) = x := by
    intro x
    rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have hpt : Function.Injective pt := by
    intro x y hxy
    have h := M.integralPointMap_injective hxy
    rw [← hE x, ← hE y]
    exact congrArg _ h
  have hptφ : ∀ x, pt (Corepresented.IntegralWeightFiltration.compHom φ x) = σ (pt x) := by
    intro x
    simp only [pt, MonoidHom.comp_apply, Corepresented.IntegralWeightFiltration.compHom_apply]
    rw [← f.integralPointMap_naturality]
    congr 1
    simp only [rationalPoints.map_apply, φ, Grp.comp_hom_hom, Category.assoc]
    rw [← Grp.comp_hom_hom E.inv E.hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have hm : ∀ x, (⇑(Corepresented.IntegralWeightFiltration.compHom φ))^[m] x = x := by
    intro x
    apply hpt
    rw [Function.Semiconj.iterate_right (f := ⇑pt) hptφ m x, hσm]
  -- The cocycle in the coordinates.
  let a' := rationalPoints.map E.inv aR
  have hpta' : pt a' = u⁻¹ * σ u := by
    simp only [pt, a', MonoidHom.comp_apply]
    rw [hE', haR]
  have ha'U : a' ∈ (Dynamic.unipotent χ').carrier (Over.mk (𝟙 _)) :=
    Dynamic.unipotent_le_comap χ E.inv _ haRU
  have hcoc : partialProd (Corepresented.IntegralWeightFiltration.compHom φ) a' m = 1 := by
    apply hpt
    rw [map_partialProd pt _ σ hptφ, hpta', partialProd_inv_mul_map, hσm, inv_mul_cancel, map_one]
  obtain ⟨b', hb'U, hab'⟩ := Corepresented.IntegralWeightFiltration.exists_eq_inv_mul_comp
    χ' φ hχ' m hm hmR ha'U hcoc
  -- The integral point `b` with `u⁻¹ α(u) = b⁻¹ α(b)`.
  let bR := rationalPoints.map E.hom b'
  have hbRU : bR ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) := by
    have h := Dynamic.unipotent_le_comap χ' E.hom _ hb'U
    have hχE : χ' ≫ E.hom = χ := by simp only [χ', Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [SubgroupFunctor.mem_comap, hχE] at h
    exact h
  have hbU : pt b' ∈ (Dynamic.unipotent lam).carrier (Over.mk (𝟙 _)) := by
    rw [← hlam]
    exact M.integralPointMap_mem_unipotent χ hbRU
  have hab : u⁻¹ * σ u = (pt b')⁻¹ * σ (pt b') := by
    rw [← hpta', hab', map_mul, map_inv, ← Corepresented.IntegralWeightFiltration.compHom_apply,
      hptφ]
  -- `w = u b⁻¹` is fixed by `α` and lies in `U_G(λ)(K)`.
  have hwU : u * (pt b')⁻¹ ∈ (Dynamic.unipotent lam).carrier (Over.mk (𝟙 _)) :=
    mul_mem hu (inv_mem hbU)
  have hwα : rationalPoints.map α.asIso.hom (u * (pt b')⁻¹) = u * (pt b')⁻¹ := by
    change σ (u * (pt b')⁻¹) = _
    have h : σ u = u * (pt b')⁻¹ * σ (pt b') := by
      calc σ u = u * (u⁻¹ * σ u) := by group
        _ = u * ((pt b')⁻¹ * σ (pt b')) := by rw [hab]
        _ = u * (pt b')⁻¹ * σ (pt b') := by group
    rw [map_mul, map_inv, h]
    group
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨d, hd⟩ := hi.exists_eq_of_mem_unipotent hαlam hwU hwα
  refine ⟨d, ?_⟩
  rw [hd, show (u * (pt b')⁻¹)⁻¹ * u = pt b' by group]
  exact ⟨bR, rfl⟩

end Langlands.Endoscopy.Weighted
