import Langlands.Geometry.Building.TameDescent.IntegerWeilChart
import Langlands.Geometry.Building.IntegerOmegaApartmentUniqueness

/-! # Transport of integer-valued apartments under Weil restriction

The character calculation adapts `WeilRestrictionCentralizer` and the
valuation pullback adapts `WeilRestrictionCompatibility`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.BruhatTits

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace IntegerWeil

section Order

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  [IsGalois k l] (v : Valuation k (WithZero (Multiplicative ℤ)))
  (w : Valuation l (WithZero (Multiplicative ℤ))) (d : ℝ)
  (he : ∀ x : kˣ, IntegerValuation.order w (Units.map (algebraMap k l).toMonoidHom x) =
    d * IntegerValuation.order v x)
  (hinv : ∀ (σ : l ≃ₐ[k] l) (x : lˣ), IntegerValuation.order w (Units.map σ.toMonoidHom x) =
    IntegerValuation.order w x)

include he hinv in
private theorem normOrder (x : lˣ) :
    d * IntegerValuation.order v (Units.map (Algebra.norm k : l →* k) x) =
      (Module.finrank k l : ℝ) * IntegerValuation.order w x := by
  have hn : Units.map (algebraMap k l).toMonoidHom (Units.map (Algebra.norm k : l →* k) x) =
      ∏ σ : l ≃ₐ[k] l, Units.map σ.toMonoidHom x := by
    apply Units.ext
    rw [Units.coe_prod]
    exact Algebra.norm_eq_prod_automorphisms k (x : l)
  rw [← he, hn]
  let f : lˣ →* Multiplicative ℤ := IntegerValuation.orderUnits w
  have hσ (σ : l ≃ₐ[k] l) : f (Units.map σ.toMonoidHom x) = f x := by
    apply Multiplicative.toAdd.injective
    have h := hinv σ x
    unfold IntegerValuation.order at h
    exact_mod_cast h
  change (((f _).toAdd : ℤ) : ℝ) = _
  rw [map_prod]
  simp_rw [hσ]
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, toAdd_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rfl

end Order

section Centralizers

variable (k l : Type u) [Field k] [Infinite k] [Field l]
  [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

local notation "b" => baseMap k l
local notation "H" => weilRestriction k l G
local notation "ev" => weilEvaluation k l G
local notation "B" => GroupScheme.baseChange b

variable {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ weilRestriction k l G}
  (C : CentralizerDatum i) (D : CentralizerDatum (weilEvaluatedTorus k l G i))

local notation "Sₗ" => Functor.obj (CommGroupScheme.baseChange b) S
local notation "iₗ" => weilEvaluatedTorus k l G i

local instance : IsAffineHom D.Z.X.hom := D.isClosedSubgroup.isAffineHom
local instance : LocallyOfFiniteType D.Z.X.hom := D.isClosedSubgroup.locallyOfFiniteType

omit [Infinite k] in
private theorem weilNorm_units_algebraMap (x : kˣ) :
    Units.map (Algebra.norm k : l →* k) (Units.map (algebraMap k l).toMonoidHom x) =
      x ^ Module.finrank k l := by
  apply Units.ext
  change Algebra.norm k (algebraMap k l (x : k)) = (x : k) ^ Module.finrank k l
  exact Algebra.norm_algebraMap (R := k) (S := l) _

variable (hS : IsSplitTorus S.toGrp)

local notation "β" => characterLattice.baseChangeEquiv b S hS

/-- On the split torus the norm pullback of a centralizer character is the extension
degree times the descended restriction of that character. -/
private theorem characterRestriction_norm (ψ : rationalCharacters D.Z) :
    Cartan.characterRestriction C.s (weilNormPullback k l D.Z
        (weilCentralizerMap k l G C D) ψ) =
      Module.finrank k l • (β).symm (Cartan.characterRestriction D.s ψ) := by
  let a := (β).symm (Cartan.characterRestriction D.s ψ)
  let χ := weilNormPullback k l D.Z (weilCentralizerMap k l G C D) ψ
  let α := (rationalCharacters.equivCharacterLattice S).symm a
  have ha : rationalCharacters.baseChange b α = characterRestrict D.s ψ := by
    apply (rationalCharacters.equivCharacterLattice Sₗ).injective
    change (β) a = Cartan.characterRestriction D.s ψ
    exact (β).apply_symm_apply _
  apply torusCharacterValue_injective hS
  intro t
  unfold torusCharacterValue
  change rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm
    (Cartan.characterRestriction C.s χ)) t =
      rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm
        (Module.finrank k l • a)) t
  have hn : (rationalCharacters.equivCharacterLattice S).symm
      (Module.finrank k l • a) = Module.finrank k l • α :=
    map_nsmul (rationalCharacters.equivCharacterLattice S).symm.toAddMonoidHom
      (Module.finrank k l) a
  rw [show Cartan.characterRestriction C.s χ = (rationalCharacters.equivCharacterLattice S)
    (characterRestrict C.s χ) from rfl, AddEquiv.symm_apply_apply, hn,
    rationalCharacterEval_nsmul, rationalCharacterEval_characterRestrict]
  have ht : rationalPoints.map (weilCentralizerMap k l G C D)
      (rationalExtend k l C.Z (rationalPoints.map C.s t)) =
      rationalPoints.map D.s (rationalExtend k l S.toGrp t) := by
    rw [rationalExtend_map]
    simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using
      congrArg (fun f : (B).obj S.toGrp ⟶ D.Z =>
        rationalPoints.map f (rationalExtend k l S.toGrp t)) (weilCentralizerMap_torus k l G C D)
  rw [show χ = weilNormPullback k l D.Z (weilCentralizerMap k l G C D) ψ from rfl,
    rationalCharacterEval_weilNormPullback, ht, ← rationalCharacterEval_characterRestrict,
    ← ha]
  exact (congrArg (Units.map (Algebra.norm k : l →* k))
    (rationalCharacterEval_extend k l S.toGrp α t)).trans
      (weilNorm_units_algebraMap k l (rationalCharacterEval α t))

variable [IsGalois k l] (v : Valuation k (WithZero (Multiplicative ℤ)))
  (w : Valuation l (WithZero (Multiplicative ℤ))) (d : ℝ)
  (he : ∀ x : kˣ, IntegerValuation.order w (Units.map (algebraMap k l).toMonoidHom x) =
    d * IntegerValuation.order v x)
  (hinv : ∀ (σ : l ≃ₐ[k] l) (x : lˣ), IntegerValuation.order w (Units.map σ.toMonoidHom x) =
    IntegerValuation.order w x)

include he hinv in
private theorem translation (z : rationalPoints C.Z) :
    d • splitCocharacterBaseChange (K := l) S hS (IntegerValuation.centralizerTranslation v C.s C.bijective z).toAdd =
      (IntegerValuation.centralizerTranslation w D.s D.bijective (rationalPoints.map (weilCentralizerMap k l G C D)
        (rationalExtend k l C.Z z))).toAdd := by
  let z' := rationalPoints.map (weilCentralizerMap k l G C D) (rationalExtend k l C.Z z)
  apply D.bijective.injective
  apply AddMonoidHom.ext
  intro ψ
  change eval Sₗ (Cartan.characterRestriction D.s ψ)
      (d • splitCocharacterBaseChange (K := l) S hS (IntegerValuation.centralizerTranslation v C.s C.bijective z).toAdd) =
    eval Sₗ (Cartan.characterRestriction D.s ψ) (IntegerValuation.centralizerTranslation w D.s D.bijective z').toAdd
  let a := (β).symm (Cartan.characterRestriction D.s ψ)
  let χ := weilNormPullback k l D.Z (weilCentralizerMap k l G C D) ψ
  have ha : characterLattice.baseChange b S a = Cartan.characterRestriction D.s ψ :=
    (β).apply_symm_apply _
  rw [map_smul, ← ha, eval_splitCocharacterBaseChange, ha, IntegerValuation.eval_centralizerTranslation]
  change d * eval S a (IntegerValuation.centralizerTranslation v C.s C.bijective z).toAdd =
    -IntegerValuation.order w (rationalCharacterEval ψ z')
  have hχ := IntegerValuation.eval_centralizerTranslation v C.s C.bijective z χ
  rw [show Cartan.characterRestriction C.s χ = Module.finrank k l • a from
    characterRestriction_norm k l G C D hS ψ, Cartan.eval_nsmul_left] at hχ
  change (Module.finrank k l : ℝ) * eval S a (IntegerValuation.centralizerTranslation v C.s C.bijective z).toAdd =
    -IntegerValuation.order v (rationalCharacterEval χ z) at hχ
  rw [show χ = weilNormPullback k l D.Z (weilCentralizerMap k l G C D) ψ from rfl,
    rationalCharacterEval_weilNormPullback] at hχ
  have hd : (Module.finrank k l : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := k) (M := l)).ne'
  apply mul_left_cancel₀ hd
  rw [mul_left_comm (Module.finrank k l : ℝ) d, hχ, mul_neg,
    normOrder k l v w d he hinv, mul_neg]

end Centralizers

private theorem pullback_conj
    {k l : Type u} [Field k] [Field l]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of l))}
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]
    {i : S.toGrp ⟶ H} {j : T.toGrp ⟶ G}
    [Mono i.hom.hom.left] [Mono j.hom.hom.left]
    (E : RootValuationTransport i j) (d : ℝ) (hd : 0 < d)
    {ψ : RootFunctionFamily T G} {a : characterLattice S}
    {g z : rationalPoints H} {z' : rationalPoints G} {r : ℝ}
    (hz : E.points z = z')
    (hψ : ψ (E.chars a) (z'⁻¹ * E.points g * z') =
      ψ (E.chars a) (E.points g) + ((d * r : ℝ) : WithTop ℝ)) :
    E.pullback d hd ψ a (z⁻¹ * g * z) = E.pullback d hd ψ a g + (r : WithTop ℝ) := by
  rw [RootValuationTransport.pullback_apply, map_mul, map_mul, map_inv, hz, hψ, rootDepthDiv_add,
    rootDepthDiv_mul, RootValuationTransport.pullback_apply]

section Valuations

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  (i : S.toGrp ⟶ weilRestriction k l G)

local notation "b" => baseMap k l
local notation "H" => weilRestriction k l G
local notation "Sₗ" => Functor.obj (CommGroupScheme.baseChange b) S
local notation "iₗ" => weilEvaluatedTorus k l G i

variable [mi : Mono i.hom.hom.left]
  [mj : Mono (weilEvaluatedTorus k l G (S := S) i).hom.hom.left] (hS : IsSplitTorus S.toGrp)
variable (v : Valuation k (WithZero (Multiplicative ℤ)))
  (w : Valuation l (WithZero (Multiplicative ℤ))) (d : ℝ) (hd : 0 < d)
  (he : ∀ x : kˣ, IntegerValuation.order w (Units.map (algebraMap k l).toMonoidHom x) =
    d * IntegerValuation.order v x)

local notation "E" => weilRootValuationTransport k l G i hS

include he in
set_option maxHeartbeats 600000 in
/-- The rescaled valuation pullback satisfies V6 on the downstairs split torus. -/
private theorem splitCompatible {ψ : RootFunctionFamily Sₗ G}
    (hψ : IsSplitTorusCompatible (S := Sₗ) iₗ (IntegerValuation.order w) ψ) :
    IsSplitTorusCompatible (S := S) i (IntegerValuation.order v) ((E).pullback d hd ψ) := by
  intro a ha s u hu
  let t := rationalExtend k l S.toGrp s
  have hχ : (rationalCharacters.equivCharacterLattice Sₗ).symm ((E).chars a) =
      rationalCharacters.baseChange b ((rationalCharacters.equivCharacterLattice S).symm a) := rfl
  have horder : IntegerValuation.order w
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice Sₗ).symm ((E).chars a)) t) =
      d * IntegerValuation.order v
        (rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm a) s) := by
    rw [hχ]
    exact (congrArg (IntegerValuation.order w) (rationalCharacterEval_extend k l S.toGrp
      ((rationalCharacters.equivCharacterLattice S).symm a) s)).trans (he _)
  apply pullback_conj (E) d hd (weilRationalPointsEquiv_map_torus k l G i s)
  have h := hψ ((E).chars a) (((E).root_iff a).2 ha) t ((E).points u)
    (((E).rootGroup_iff a u).2 hu)
  rw [horder, neg_mul_eq_mul_neg] at h
  exact h

variable [Infinite k] [IsGalois k l]
  (C : CentralizerDatum i) (D : CentralizerDatum (weilEvaluatedTorus k l G i))
  (hinv : ∀ (σ : l ≃ₐ[k] l) (x : lˣ), IntegerValuation.order w (Units.map σ.toMonoidHom x) =
    IntegerValuation.order w x)

include he hinv in
private theorem centralizerCompatible {ψ : RootFunctionFamily Sₗ G}
    (hψ : IntegerValuation.IsCentralizerCompatible (S := Sₗ) w iₗ D.j D.s D.bijective ψ) :
    IntegerValuation.IsCentralizerCompatible (S := S) v i C.j C.s C.bijective ((E).pullback d hd ψ) := by
  intro a ha z u hu
  let z' := rationalPoints.map (weilCentralizerMap k l G C D) (rationalExtend k l C.Z z)
  have htr : (IntegerValuation.centralizerTranslation w D.s D.bijective z').toAdd = d • (E).cochars (IntegerValuation.centralizerTranslation v C.s C.bijective z).toAdd :=
    (translation k l G C D hS v w d he hinv z).symm
  apply pullback_conj (E) d hd (weilCentralizerMap_rational k l G C D z).symm
  have h := hψ ((E).chars a) (((E).root_iff a).2 ha) z' ((E).points u)
    (((E).rootGroup_iff a u).2 hu)
  rw [htr, map_smul, smul_eq_mul, (E).eval_eq] at h
  exact h

end Valuations

section Chart

variable {k l : Type u} [Field k] [Field l]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of l))}
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ H} {j : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] [Mono j.hom.hom.left]
  (E : RootValuationTransport i j) (d : ℝ) (hd : 0 < d)
  {ω : kˣ → ℝ} {ν : lˣ → ℝ} (D : KPApartmentData j ν)
  (hω : ∀ ψ ∈ D.carrier, IsSplitTorusCompatible i ω (E.pullback d hd ψ))

local notation "P" => E.apartment d hd D hω
local notation "a" => E.apartmentAffineEquiv d hd D hω

private theorem sharp (x : (P).Apartment) (r : ℝ) :
    ((P).sharpFiltration x (fun _ => r)).map E.points.toMonoidHom =
      D.sharpFiltration ((a) x) (fun _ => d * r) := by
  have hf (b : relativeRoots i) :
      ((P).filtration x b.1 r).map E.points.toMonoidHom =
        D.filtration ((a) x) (E.rootsEquiv b).1 (d * r) := by
    ext y
    obtain ⟨g, rfl⟩ := E.points.surjective y
    rw [E.rootsEquiv_val]
    exact (Subgroup.mem_map_iff_mem (show Function.Injective E.points.toMonoidHom from
      E.points.injective)).trans (E.mem_filtration_iff d hd D hω x b.1 r g).symm
  rw [KPApartmentData.sharpFiltration_eq_iSup, KPApartmentData.sharpFiltration_eq_iSup,
    Subgroup.map_iSup]
  apply le_antisymm
  · refine iSup_le fun b => ?_
    rw [hf]
    exact le_iSup (fun c : relativeRoots j => D.filtration ((a) x) c.1 (d * r)) (E.rootsEquiv b)
  · refine iSup_le fun c => ?_
    obtain ⟨b, rfl⟩ := E.rootsEquiv.surjective c
    rw [← hf]
    exact le_iSup_of_le b le_rfl

private theorem chart {D₀ : KPApartmentData i ω} (heq : (P) = D₀) :
    ∃ (A : D₀.Apartment ≃ᵃ[ℝ] D.Apartment) (Φ : D₀.ReducedBuilding ≃ D.ReducedBuilding),
      (∀ g x, Φ (g • D₀.apartmentMap x) = E.points g • D.apartmentMap (A x)) ∧
      (∀ ψ : D₀.Apartment →ᵃ[ℝ] ℝ,
        d • AffineRootSystem.affineFunctionalTransport A ψ ∈ D.affineRoots ↔
          ψ ∈ D₀.affineRoots) ∧
      ∀ x r, (D₀.sharpFiltration x (fun _ => r)).map E.points.toMonoidHom =
        D.sharpFiltration (A x) (fun _ => d * r) := by
  subst D₀
  exact ⟨(a), E.buildingEquiv d hd D hω, E.buildingEquiv_smul_apartmentMap d hd D hω,
    E.affineFunctionalEquiv_mem_affineRoots_iff d hd D hω, sharp E d hd D hω⟩

end Chart

end IntegerWeil

open IntegerWeil

/-- Weil restriction compares the two reduced buildings and rescales all the
constant-depth root subgroups by the factor on orders. -/
theorem integerWeilChart : IntegerWeilChartStatement.{u} := by
  intro k l _ _ _ _ _ _ v w d hd he hinv G _ _ _ B j _ Z D hD
  let hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  let E : RootValuationTransport B.i j := weilRootValuationTransport k l G B.i hS
  have hω : ∀ ψ ∈ D.carrier, IsSplitTorusCompatible B.i (IntegerValuation.order v)
      (E.pullback d hd ψ) := fun _ hψ =>
    splitCompatible k l G B.i hS v w d hd he (D.isSplitTorusCompatible_of_mem hψ)
  have hP : IntegerValuation.IsOmegaCompatible v (E.apartment d hd D hω) B.centralizer := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact centralizerCompatible k l G B.i hS v w d hd he B.centralizer Z hinv (hD ψ hψ)
  exact chart E d hd D hω (hP.eq_of_isMaximalSplitTorus B.isOmegaCompatible
    B.isConnectedReductive B.isMaximalSplitTorus)

end Langlands.Geometry.Building
