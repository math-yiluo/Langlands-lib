import Langlands.Endoscopy.GenericIntertwining.InversionEntries
import Langlands.GroupScheme.Rational.RootSubgroupLieImage

/-! # Counting the coordinates of an inversion subgroup by its tangent space -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

namespace IntegralChart

open IntegralModel IntegralModel.DynamicUnipotent GroupScheme.Corepresented.UnipotentPrimitive
open RelativeRoot

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G D : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] (M : IntegralModel ↥𝒪[F] F G)

/-- Choose the homogeneous coordinates and count them using their infinitesimal parts. -/
theorem counted_model [Smooth M.group.X.hom]
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∃ q : IntegralChart F (subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)))
        {t | (t : rationalPoints G) ∈ M.integralPoints},
      q.n = Module.finrank F (tangentSubmodule (Dynamic.unipotent (M.genericCocharacter χ))) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  obtain ⟨n, d, y, hd, hhom, hy⟩ := exists_coordinates M χ
  let E := subgroupCoordinates M χ hy
  refine ⟨⟨n, E, d, ?_, ?_⟩, ?_⟩
  · intro g i v v' he
    let w := v' - v
    have hw : ∀ j, d j ≤ d i - 1 → w j = 0 := by
      intro j hj
      exact sub_eq_zero.mpr (he j (by have := hd i; omega)).symm
    have hh := symm_mul_apply_add_of_mulEquiv hy d hhom hd (subgroupMulEquiv M χ)
      E.toEquiv (fun h j => subgroupCoordinates_symm_apply M χ hy h j) g v w (d i - 1) hw i (by omega)
    change E.symm (g * E (v+w)) i = E.symm (g * E v) i + w i at hh
    rw [show v + w = v' by dsimp [w]; abel] at hh
    rw [hh]
    simp only [w, Pi.sub_apply]
    abel
  · intro x
    exact Set.ext_iff.mp (subgroupCoordinates_preimage_integralPoints M χ hy) x
  · let u := Dynamic.Affine.unipotentHom (M.genericCocharacter χ)
    have hc := Dynamic.Affine.isClosedSubgroup_unipotentHom (M.genericCocharacter χ)
    have : IsAffineHom (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom :=
      hc.isAffineHom
    have : Mono u.hom.hom := hc.mono_overHom
    change n = _
    rw [← (Dynamic.Affine.isRepresentedBy_unipotentHom (M.genericCocharacter χ)).2,
      tangentSubmodule_range u, ← (unipotentLieEquiv M χ hy).finrank_eq]
    simp

/-- Count in the ambient tangent space after restriction to a smooth closed model. -/
theorem counted_closed (P : SubgroupFunctor G) {p : D ⟶ G}
    (hp : P.IsRepresentedBy p) (hc : IsClosedSubgroup p)
    (L : IntegralModel ↥𝒪[F] F D) [Smooth L.group.X.hom] (j : L.Hom M p)
    (hj : IsClosedSubgroup j.hom) (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ L.group) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∃ q : IntegralChart F
      ((subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter (χ ≫ j.hom)))).subgroupOf
        (subgroupFunctorPoints P)) {x | (x.val : rationalPoints G) ∈ M.integralPoints},
      q.n = Module.finrank F (tangentSubmodule
        (Dynamic.unipotent (M.genericCocharacter (χ ≫ j.hom)) ⊓ P)) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have : IsClosedImmersion p.hom.hom.left := hc
  have : IsAffine D.X.left := isAffine_of_isAffineHom p.hom.hom.left
  let : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
  let e := rationalPointSubgroupHomeomorph F P p hp hc
  have he : M.genericCocharacter (χ ≫ j.hom) = L.genericCocharacter χ ≫ p := by
    simp only [genericCocharacter, Dynamic.baseChangeCocharacter, Functor.map_comp,
      Category.assoc, j.generic_comm]
  let U := subgroupFunctorPoints (Dynamic.unipotent (L.genericCocharacter χ))
  let V := (subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter (χ ≫ j.hom)))).subgroupOf
    (subgroupFunctorPoints P)
  have h : ∀ x, x ∈ U ↔ e x ∈ V := by
    intro x
    dsimp only [U, V]
    rw [he, Dynamic.unipotent_eq_comap_of_isClosedSubgroup _ p hc]
    rfl
  have : IsAffineHom D.X.hom := hc.isAffineHom
  have : Mono p.hom.hom := hc.mono_overHom
  obtain ⟨q, hq⟩ := counted_model L χ
  have ht : ∀ x : U, (restrict e U V h x).val.val ∈ M.integralPoints ↔
      x.val ∈ L.integralPoints := by
    intro x
    rw [j.integralPoints_eq_comap hj]
    rfl
  refine ⟨q.transport (H' := {x : V | x.val.val ∈ M.integralPoints}) (restrict e U V h) ht, ?_⟩
  change q.n = _
  have swap (Q : SubgroupFunctor G) : Q ⊓ P = P ⊓ Q := by
    apply SubgroupFunctor.ext
    intro A
    exact inf_comm (Q.carrier A) (P.carrier A)
  rw [hq, he, Dynamic.unipotent_eq_comap_of_isClosedSubgroup _ p hc,
    swap, ← hp.2, ← SubgroupFunctor.map_comap, tangentSubmodule_map]
  exact (Submodule.equivMapOfInjective _ (Lie.targetMapLinear_injective p F) _).finrank_eq

/-- A chart whose count is intrinsic to the intersection of the two generic radicals. -/
theorem counted_intersection [Smooth M.group.X.hom]
    (χ ψ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
    (h : SubgroupFunctor.range χ ≤ Dynamic.centralizer ψ)
    (hZ : Dynamic.centralizer (M.genericCocharacter ψ) ≤
      Dynamic.centralizer (M.genericCocharacter χ)) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∃ q : IntegralChart F
        ((subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter ψ))).subgroupOf
          (subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ))))
      {x | (x.val : rationalPoints G) ∈ M.integralPoints},
      q.n = Module.finrank F (tangentSubmodule (Dynamic.unipotent (M.genericCocharacter χ) ⊓
        Dynamic.unipotent (M.genericCocharacter ψ))) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let p := Dynamic.Affine.parabolicHom (M.genericCocharacter ψ)
  have hc := Dynamic.Affine.isClosedSubgroup_parabolicHom (M.genericCocharacter ψ)
  have hr := M.range_parabolicHom_genericCocharacter ψ
  let L := DynamicParabolic.model M ψ p hc hr
  let j := DynamicParabolic.inclusion M ψ p hc hr
  have : Smooth L.group.X.hom := DynamicParabolic.smooth_model M ψ p hc hr
  have hp := Dynamic.Affine.isRepresentedBy_parabolicHom ψ
  have hP := h.trans (Dynamic.centralizer_le_parabolic ψ)
  let χ' : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ L.group := hp.factorHom χ hP
  have he : χ' ≫ j.hom = χ := hp.factorHom_comp χ hP
  have ht := counted_closed M _ (Dynamic.Affine.isRepresentedBy_parabolicHom _) hc L j
    (DynamicParabolic.closedImmersion_inclusion M ψ p hc hr) χ'
  rw [he] at ht
  obtain ⟨q, hq⟩ := ht
  rw [Dynamic.unipotent_inf_parabolic_eq_unipotent_inf_unipotent _ _ hZ] at hq
  exact ⟨q.transport (intersection _ _ hZ) fun _ => Iff.rfl, hq⟩

end IntegralChart

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}


/-- The tangent dimension of the actual inversion group. -/
def inversionDimension (a : Lift (datum χ) (datum ψ)) : ℕ :=
  Module.finrank k (RelativeRoot.tangentSubmodule (Dynamic.unipotent ψ ⊓
    Dynamic.unipotent (Dynamic.oppositeCocharacter (moved χ a.rep))))

namespace CompactModel.IntegralLift

variable {C : CompactModel i} (a : Lift (datum χ) (datum ψ))

omit [LocallyOfFiniteType G.X.hom] in
/-- The count can be fixed in advance at the intrinsic tangent dimension. -/
theorem counted_inversion (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ)
    (T : C.IntegralLift) : ∃ q : IntegralChart k (complement a) (inversionLevel a C.K),
      q.n = inversionDimension a := by
  have : Smooth T.M.group.X.hom := T.smooth
  obtain ⟨s, hs⟩ := T.extendsOn _ hχ
  obtain ⟨t, ht⟩ := T.extendsOn _ hψ
  have hs' : T.M.genericCocharacter (Dynamic.oppositeCocharacter s ≫ T.inclusion) =
      Dynamic.oppositeCocharacter (moved χ a.rep) := by
    rw [show Dynamic.oppositeCocharacter s ≫ T.inclusion =
      Dynamic.oppositeCocharacter (s ≫ T.inclusion) from Category.assoc _ _ _,
      T.M.genericCocharacter_opposite, hs]
  have hZ : Dynamic.centralizer (T.M.genericCocharacter (Dynamic.oppositeCocharacter s ≫ T.inclusion)) ≤
      Dynamic.centralizer (T.M.genericCocharacter (t ≫ T.inclusion)) := by
    rw [hs', ht, Dynamic.centralizer_oppositeCocharacter]
    exact (centralizer_eq C.level a hχ hψ).le
  have h := IntegralChart.counted_intersection T.M _ _
    (Dynamic.range_comp_le_centralizer_comp T.inclusion t (Dynamic.oppositeCocharacter s)) hZ
  rw [hs', ht] at h
  obtain ⟨q, hq⟩ := h
  have he : inversionLevel a C.K = {x : complement a | x.val.val ∈ T.M.integralPoints} :=
    Set.ext fun x => T.level _ hψ x.val.val x.val.property
  rw [he]
  exact ⟨q, hq⟩

/-- The chart chosen with its dimension constraint. -/
def countedChart (T : C.IntegralLift) (a : Lift (datum χ) (datum ψ))
    (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ) :
    IntegralChart k (complement a) (inversionLevel a C.K) :=
  (counted_inversion a hχ hψ T).choose

variable [MeasurableSpace k] [BorelSpace k] {m : ℕ}

open ClassicalTable HarmonicAnalysis

/-- Index the chart by root entries with total count given by the tangent dimension. -/
def countedEntries (T : C.IntegralLift) (a : Lift (datum χ) (datum ψ))
    (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ)
    (μ₀ : AdditiveHaarMeasure k) (n : Root m → ℕ) (I : Finset (Root m))
    (hn : ∑ r ∈ I, n r = inversionDimension a) : EntryChart (RootEntries.integral μ₀ n) I a C.K := by
  let E := RootEntries.integral μ₀ n
  let q := T.countedChart a hχ hψ
  have hc : Fintype.card (E.Slot I) = Fintype.card (Fin q.n) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort (f := fun r => E.count r)]
    exact hn.trans (counted_inversion a hχ hψ T).choose_spec.symm
  let σ := Fintype.equivOfCardEq hc
  exact ⟨q.triangular E I σ, q.triangular_level E I σ (fun _ => RootEntries.integer_set)⟩

end CompactModel.IntegralLift
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
