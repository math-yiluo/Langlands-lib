import Langlands.Geometry.Building.IntegerCentralizerFieldRestriction
import Langlands.Geometry.Building.IntegerOmegaApartmentUniqueness
import Langlands.Geometry.Building.IntegerValuationLocalComparison
import Langlands.Geometry.Building.RootBuildingFieldExtension
import Langlands.Geometry.Building.TameDescent.RescaleApartment

/-! # Exact ramified preimages of root filtrations -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison Langlands.BruhatTits

universe u

namespace Langlands.Geometry.Building.IntegerValuation

section Rescale

variable {k : Type u} [Field k]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left]
  {v v' : Valuation k (WithZero (Multiplicative ℤ))} {c : ℝ} (hc : 0 < c)
  (horder : ∀ t : kˣ, order v' t = c * order v t)
  {D : KPApartmentData i (order v)} {C : CentralizerDatum i}

omit [IsAffineHom G.X.hom] [Mono i.hom.hom.left] in
include horder in
private theorem centralizerTranslation_rescale (z : rationalPoints C.Z) :
    (centralizerTranslation v' C.s C.bijective z).toAdd =
      c • (centralizerTranslation v C.s C.bijective z).toAdd := by
  apply C.bijective.1
  apply AddMonoidHom.ext
  intro χ
  change eval S (Cartan.characterRestriction C.s χ) _ =
    eval S (Cartan.characterRestriction C.s χ) (c • _)
  rw [map_smul, smul_eq_mul, eval_centralizerTranslation,
    eval_centralizerTranslation, horder, mul_neg]

private theorem omegaCompatible_rescale (hD : IsOmegaCompatible v D C) :
    IsOmegaCompatible v' ((D.rescale c hc).reindexOrder (funext horder).symm) C := by
  intro ψ hψ
  rw [KPApartmentData.reindexOrder_carrier] at hψ
  obtain ⟨φ, hφ, rfl⟩ := hψ
  intro a ha z u hu
  rw [RootFunctionFamily.rescale_apply_eq_map, RootFunctionFamily.rescale_apply_eq_map,
    hD φ hφ a ha z u hu, centralizerTranslation_rescale (C := C) horder z, map_smul,
    smul_eq_mul]
  cases φ a u using WithTop.recTopCoe with
  | top => simp only [WithTop.top_add, WithTop.map_top]
  | coe y =>
    rw [← WithTop.coe_add, WithTop.map_coe, WithTop.map_coe, ← WithTop.coe_add, mul_add]

end Rescale

section FieldExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left]

local notation "b" => algebraBaseMap k K
local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S
local notation "G_K" => baseChanged k K G
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) i
private instance extendedAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

private instance extendedMono : Mono (i_K).hom.hom.left := by
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  change Mono ((Over.pullback b).map i.hom.hom).left
  infer_instance

/-- With the same split torus on both sides, the scaled apartment maps
into the upstairs apartment and its reduced building. All nonzero
root filtrations are the preimages at the corresponding scaled depth. -/
theorem exists_mulDepth_apartment_comparison
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    {v : Valuation k (WithZero (Multiplicative ℤ))}
    (w : Valuation K (WithZero (Multiplicative ℤ))) {c : ℝ} (hc : 0 < c)
    (horder : ∀ t : kˣ, order w (Units.map (algebraMap k K).toMonoidHom t) = c * order v t)
    (hnontrivial : ∃ t : kˣ, order v t ≠ 0)
    (C : CentralizerDatum i) (D : KPApartmentData i (order v)) (hD : IsOmegaCompatible v D C)
    (E : KPApartmentData (S := S_K) (G := G_K) (i_K) (order w))
    (hK : Function.Bijective (Cartan.restrictionEvaluation (S := S_K)
      ((GroupScheme.baseChange b).map C.s)))
    (hE : ∀ ψ ∈ E.carrier, IsCentralizerCompatible w (S := S_K) (i_K)
      ((GroupScheme.baseChange b).map C.j) ((GroupScheme.baseChange b).map C.s) hK ψ) :
    ∃ (e : D.Apartment → E.Apartment) (f : D.ReducedBuilding → E.ReducedBuilding),
      (∀ x, RootFunctionFamily.fieldRestrict (k := k) (e x).val =
        x.val.rescale c) ∧
      (∀ x a, a ≠ 0 → ∀ r : ℝ, D.filtration x a r =
        (E.filtration (e x) (characterLattice.baseChange b S a) (c * r)).comap
          (rationalExtend k K G)) ∧
      (∀ x, f (D.apartmentMap x) = E.apartmentMap (e x)) ∧
      (∀ g z, f (g • z) = rationalExtend k K G g • f z) ∧
      Function.Injective (fun y : E.Apartment => RootFunctionFamily.fieldRestrict (k := k) y.val) := by
  have : LocallyOfFiniteType G.X.hom := inferInstance
  let v' := w.comap (algebraMap k K)
  have heq (t : kˣ) : order w (Units.map (algebraMap k K).toMonoidHom t) = order v' t := by
    unfold order
    rw [orderUnits_toAdd, orderUnits_toAdd]
    rfl
  have hv' (t : kˣ) : order v' t = c * order v t := (heq t).symm.trans (horder t)
  have hv'₀ : ∃ t : kˣ, order v' t ≠ 0 := by
    obtain ⟨t, ht⟩ := hnontrivial
    exact ⟨t, by rw [hv']; exact mul_ne_zero hc.ne' ht⟩
  let hS := hi.1.1
  have hpair : RelativeRoot.HasOppositeFactorPairs i := fun a ha u hu hu₁ =>
    (rootRankOneFactorization.{u} k G hG S i hi a ha u hu hu₁).1.exists
  let A := fieldRestrictApartment hS v' w heq i hpair hv'₀ E
  have hA : IsOmegaCompatible v' A C :=
    fieldRestrictApartment_isOmegaCompatible hS v' w heq i hpair hv'₀ E C hK hE
  have hsame : A = (D.rescale c hc).reindexOrder (funext hv').symm :=
    hA.eq_of_isMaximalSplitTorus (omegaCompatible_rescale hc hv' hD) hG hi
  have hmem (x : D.Apartment) : (D.rescaleAffineEquiv hc x).val ∈ A.carrier := by
    rw [hsame, KPApartmentData.reindexOrder_carrier]
    exact (D.rescaleAffineEquiv hc x).mem
  let ω : Kˣ →* Multiplicative ℝ := (Int.castAddHom ℝ).toMultiplicative.comp (orderUnits w)
  have hω : ∃ t : kˣ, (ω (Units.map (algebraMap k K).toMonoidHom t)).toAdd ≠ 0 := by
    obtain ⟨t, ht⟩ := hv'₀
    exact ⟨t, fun h => ht ((heq t).symm.trans h)⟩
  let R := KPApartmentData.fieldRestrict i hS hpair ω hω E
  let d : D.Apartment → R.Apartment := fun x => ⟨_, hmem x⟩
  let e : D.Apartment → E.Apartment := fun x =>
    KPApartmentData.fieldExtendPoint i hS hpair ω hω E (d x)
  have he (x : D.Apartment) : RootFunctionFamily.fieldRestrict (k := k) (e x).val =
      x.val.rescale c :=
    congrArg KPApartmentData.Apartment.val
      (KPApartmentData.fieldRestrictPoint_fieldExtendPoint i hS hpair ω hω E (d x))
  have hdepth (x : D.Apartment) (a : characterLattice S) (ha : a ≠ 0) (r : ℝ) :
      D.filtration x a r =
        (E.filtration (e x) (characterLattice.baseChange b S a) (c * r)).comap
          (rationalExtend k K G) := by
    rw [← D.filtration_rescalePoint hc x a r]
    apply SetLike.ext'
    change rootFiltration i (x.val.rescale c) a (c * r) = _
    rw [← he x]
    exact rootFiltration_fieldRestrict i hS (e x).val a ha (c * r)
  have hesmul (n : normalizerPoints i) (x : D.Apartment) :
      e (n • x) = normalizerPointsFieldExtend (K := K) i n • e x := by
    have hval := congrArg KPApartmentData.Apartment.val (D.rescaleAffineEquiv_smul hc n x)
    have hd : d (n • x) = n • d x := KPApartmentData.Apartment.ext hval
    exact (congrArg (KPApartmentData.fieldExtendPoint i hS hpair ω hω E) hd).trans
      (KPApartmentData.fieldExtendPoint_normalizer i hS hpair ω hω E n (d x))
  let : MulAction (rationalPoints G) E.ReducedBuilding :=
    MulAction.compHom E.ReducedBuilding (rationalExtend k K G)
  let p : D.Apartment →[normalizerPoints i] E.ReducedBuilding :=
    ⟨fun x => E.apartmentMap (e x), fun n x => by
      change E.apartmentMap (e (n • x)) = rationalExtend k K G n.val • E.apartmentMap (e x)
      rw [hesmul, E.apartmentMap_smul, normalizerPointsFieldExtend_coe]⟩
  have hp (x : D.Apartment) : D.sharpFixerFamily x ≤
      MulAction.stabilizer (rationalPoints G) (p x) := by
    change D.sharpFixer {x} ≤ (E.reducedFixer (E.apartmentMap (e x))).comap (rationalExtend k K G)
    refine iSup_le fun a : relativeRoots i => ?_
    rw [D.rootFixer_singleton, hdepth x a.val a.property.1 0, mul_zero]
    have haK : characterLattice.baseChange b S a.val ∈ relativeRoots (T := S_K) (i_K) :=
      (mem_roots_baseChange_iff (K := K) G S hS i a.val).mpr a.property
    let aK : relativeRoots (T := S_K) (i_K) := ⟨characterLattice.baseChange b S a.val, haK⟩
    apply Subgroup.comap_mono
    rw [← E.rootFixer_singleton aK (e x)]
    exact (E.rootFixer_le_sharpFixer aK {e x}).trans (E.sharpFixer_le_reducedFixer (e x))
  let f := ApartmentQuotient.lift D.sharpFixerFamily p hp
  refine ⟨e, f, he, hdepth, ApartmentQuotient.lift_apartment D.sharpFixerFamily p hp, f.map_smul,
    fun y z hyz => ?_⟩
  exact KPApartmentData.fieldRestrictPoint_injective i hS hpair ω hω E
    (KPApartmentData.Apartment.ext hyz)

end FieldExtension

/-- **Root filtrations under a field extension with scaled order.** Let `K/k` be a field
extension and `G` a smooth connected reductive group over `k` with maximal split torus
`i : S → G` and centralizer datum `C`. Let `v`, `w` be discrete valuations of `k` and `K`
whose orders satisfy `ord_w(t) = c · ord_v(t)` on `kˣ` for some `c > 0`, with `v` nontrivial.
Let `D` be an apartment class for `(G, S)` over `k`, compatible with `v` on the centralizer,
and `E` an apartment class for the base change `(G_K, S_K)` with order `ord_w`, compatible
with `w` on the base-changed centralizer. Then there are maps `e` of apartments and `f` of
reduced buildings such that the literal restriction of `e x` is the rescaled point
`c · x`, every nonzero root filtration of `D` at `x` and depth `r` is the preimage of the
root filtration of `E` at `e x` and depth `c · r`, `f` extends `e` and is equivariant for
`G(k) → G(K)`, and literal restriction is injective on the upper apartment. -/
def RamifiedRootFiltrationComparisonStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    {i : S.toGrp ⟶ G} [Mono i.hom.hom.left],
    IsConnectedReductive G → IsMaximalSplitTorus i →
    ∀ (v : Valuation k (WithZero (Multiplicative ℤ)))
      (w : Valuation K (WithZero (Multiplicative ℤ))) (c : ℝ), 0 < c →
      (∀ t : kˣ, order w (Units.map (algebraMap k K).toMonoidHom t) = c * order v t) →
      (∃ t : kˣ, order v t ≠ 0) →
      ∀ (C : CentralizerDatum i) (D : KPApartmentData i (order v)), IsOmegaCompatible v D C →
      ∀ (E : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj S)
          (G := baseChanged k K G) ((GroupScheme.baseChange (algebraBaseMap k K)).map i)
          (order w))
        (hK : Function.Bijective (Cartan.restrictionEvaluation
          (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj S)
          ((GroupScheme.baseChange (algebraBaseMap k K)).map C.s))),
        (∀ ψ ∈ E.carrier, IsCentralizerCompatible w
          (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj S)
          ((GroupScheme.baseChange (algebraBaseMap k K)).map i)
          ((GroupScheme.baseChange (algebraBaseMap k K)).map C.j)
          ((GroupScheme.baseChange (algebraBaseMap k K)).map C.s) hK ψ) →
        ∃ (e : D.Apartment → E.Apartment) (f : D.ReducedBuilding → E.ReducedBuilding),
          (∀ x, RootFunctionFamily.fieldRestrict (k := k) (e x).val = x.val.rescale c) ∧
          (∀ x a, a ≠ 0 → ∀ r : ℝ, D.filtration x a r =
            (E.filtration (e x) (characterLattice.baseChange (algebraBaseMap k K) S a)
              (c * r)).comap (rationalExtend k K G)) ∧
          (∀ x, f (D.apartmentMap x) = E.apartmentMap (e x)) ∧
          (∀ g z, f (g • z) = rationalExtend k K G g • f z) ∧
          Function.Injective
            (fun y : E.Apartment => RootFunctionFamily.fieldRestrict (k := k) y.val)

theorem ramifiedRootFiltrationComparison : RamifiedRootFiltrationComparisonStatement.{u} := by
  intro k K _ _ _ S G _ _ i _ hG hi v w c hc horder hnt C D hD E hK hE
  exact exists_mulDepth_apartment_comparison hG hi w hc horder hnt C D hD E hK hE


end Langlands.Geometry.Building.IntegerValuation
