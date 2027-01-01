import Langlands.Stabilization.Ordinary.Spectral.SourceTensorCoverage

/-! # Transfer tensors at a fixed projected level -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Endoscopy.Global Langlands.RestrictedTensor Langlands.Stabilization.Geometric
open Langlands.TraceFormula.Ordinary CentralFibre

namespace Langlands.Stabilization.Ordinary.Spectral

open DiscreteInduction RealizedLevels RealizedLevels.Discrete
attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

universe w
variable {F : Type} [Field F] [NumberField F]

section Insertion
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {A : CentralDatum F G} (L : A.Level)

theorem adelic_levelInclusion (g : L.space) (p : localDomain L.V A.Z) :
    (L.adelic g).val (levelInclusion L p) = g.val p := by
  have he : awayPart F G L.V (levelInclusion L p).val = 1 := by
    apply Subtype.ext
    change (ofPlaces F G L.V (atPlaces F G L.V (ofPlaces F G L.V p.val)))⁻¹ *
      ofPlaces F G L.V p.val = 1
    rw [atPlaces_ofPlaces, inv_mul_cancel]
  have hu : awayUnit L.K (awayCenter L.V A.Z) (A.ζ.comp (awayInclusion L.V A.Z)) 1 = 1 := by
    simpa using awayUnit_mul (ζ := A.ζ.comp (awayInclusion L.V A.Z)) L.unramified L.K.one_mem 1
  rw [L.adelic_apply, extend_apply, he, hu, mul_one,
    show atPlaces F G L.V (levelInclusion L p).val = p.val from atPlaces_ofPlaces _ _ _ _,
    extendByZero_of_mem _ p.property]

private theorem exists_levelInclusion (x : domain A.Z)
    (hx : ∀ v ∉ L.V, atPlace F G v x.val = 1) :
    ∃ p, levelInclusion L p = x := by
  have he : ofPlaces F G L.V (atPlaces F G L.V x.val) = x.val := by
    apply ext_atPlace F G
    intro v
    by_cases hv : v ∈ L.V
    · exact atPlace_ofPlaces F G L.V ⟨v, hv⟩ _
    · rw [atPlace_ofPlaces_of_notMem F G L.V hv, hx v hv]
  exact ⟨⟨atPlaces F G L.V x.val, show ofPlaces F G L.V _ ∈ domain A.Z from he.symm ▸ x.property⟩,
    Subtype.ext he⟩
end Insertion

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {B : PlaceTests F}
  {V W : Finset (Place F)}

namespace DiscreteInduction.Coordinates

variable (C : Coordinates B G) (i : G.Index)

private theorem split_blocks (h : V ⊆ W) (u : ↥(blocks W) → ℂ) :
    ∏ b, u b = (∏ b : ↥(blocks W \ blocks V), u ⟨b.val, Finset.sdiff_subset b.property⟩) *
      ∏ b : ↥(blocks V), u ⟨b.val, blocks_mono h b.property⟩ := by
  let e : ↥(blocks V) ⊕ ↥(blocks W \ blocks V) ≃ ↥(blocks W) :=
    { toFun := Sum.elim (fun b => ⟨b.val, blocks_mono h b.property⟩)
        (fun b => ⟨b.val, Finset.sdiff_subset b.property⟩)
      invFun := fun b => if hb : b.val ∈ blocks V then .inl ⟨b.val, hb⟩ else
        .inr ⟨b.val, Finset.mem_sdiff.mpr ⟨b.property, hb⟩⟩
      left_inv := by
        rintro (b | b)
        · simp [b.property]
        · simp [(Finset.mem_sdiff.mp b.property).2]
      right_inv := by intro b; dsimp only; split_ifs <;> rfl }
  rw [← e.prod_comp, Fintype.prod_sum_type, mul_comm]
  rfl

/-- On a single global component, specialize the extra finite factors to
identity. The resulting tensor works simultaneously at all inserted points. -/
theorem specialize (h : V ⊆ W) (t : B.At W) :
    ∃ s : B.At V, ∀ x : AdelicGroupPoints F (G.component i).G,
      (∀ v ∉ V, atPlace F (G.component i).G v x = 1) → C.eval i x V s = C.eval i x W t := by
  induction t using PiTensorProduct.induction_on with
  | add f g hf hg =>
    obtain ⟨u, hu⟩ := hf
    obtain ⟨v, hv⟩ := hg
    exact ⟨u + v, fun x hx => by rw [map_add, map_add, hu x hx, hv x hx]⟩
  | smul_tprod r f =>
    let c := ∏ b : ↥(blocks W \ blocks V), C.block i 1 b.val
      (f ⟨b.val, Finset.sdiff_subset b.property⟩)
    let g := fun b : ↥(blocks V) => f ⟨b.val, blocks_mono h b.property⟩
    refine ⟨r • c • PiTensorProduct.tprod ℂ g, fun x hx => ?_⟩
    rw [map_smul, map_smul, map_smul, eval_tprod, eval_tprod, split_blocks h]
    apply congrArg (r • ·)
    rw [smul_eq_mul]
    refine congrArg (· * _) (Finset.prod_congr rfl ?_)
    rintro ⟨_ | p, hb⟩ _
    · exact absurd (none_mem_blocks V) (Finset.mem_sdiff.mp hb).2
    have hp : Sum.inr p ∉ V := fun hp =>
      (Finset.mem_sdiff.mp hb).2 ((some_mem_blocks V p).mpr hp)
    have he : (C.loc (.inr p) i).atPlace 1 = (C.loc (.inr p) i).atPlace x := by
      apply toPlacePoints_injective (C.loc (.inr p) i)
      rw [toPlacePoints_atPlace, toPlacePoints_atPlace, hx _ hp, map_one]
    simp only [block, he]

variable {C} {L M : D.Level}

private theorem inserted_eval (ht : C.Fits M M.V) (t : B.At M.V)
    (x : domain (D.component i).A.Z) (hx : ∀ v ∉ M.V, atPlace F (G.component i).G v x.val = 1) :
    (ht.adelic t i).val x = C.eval i x.val M.V t := by
  obtain ⟨p, rfl⟩ := exists_levelInclusion (M.test i) x (by rw [M.places i]; exact hx)
  rw [ht.adelic_apply, adelic_levelInclusion, ht.atLevel_apply]
  rfl

/-- Descend a tensor realization from any larger set of places on one component. -/
theorem Fits.restrict_component (hs : C.Fits L L.V) (ht : C.Fits M M.V)
    (h : L.V ⊆ M.V) (t : B.At M.V) (f : L.Tests)
    (he : ht.adelic t i = (L.test i).adelic (f i)) :
    ∃ s, hs.atLevel s i = f i := by
  obtain ⟨s, hs'⟩ := C.specialize i h t
  refine ⟨s, Subtype.ext (funext fun p => ?_)⟩
  let x := levelInclusion (L.test i) p
  have hx : ∀ v ∉ L.V, atPlace F (G.component i).G v x.val = 1 := by
    intro v hv
    exact atPlace_ofPlaces_of_notMem F _ (L.test i).V (by rwa [L.places i]) _
  rw [hs.atLevel_apply]
  exact (hs' x.val hx).trans ((inserted_eval i ht t x (fun v hv => hx v (fun a => hv (h a)))).symm.trans
    ((congrArg (fun z => z.val x) he).trans (adelic_levelInclusion (L.test i) (f i) p)))

end DiscreteInduction.Coordinates

namespace DiscreteDomain

theorem localPoint_surjective (L : D.Level) (i : G.Index) :
    Function.Surjective (localPoint L i) := by
  intro p
  let q : localDomain L.V (D.component i).A.Z := L.places i ▸ p
  obtain ⟨y, hy⟩ := (domainEquiv (matches_component D i) L.arch).surjective q
  refine ⟨y, ?_⟩
  change ((L.places i).symm ▸ domainEquiv (matches_component D i) L.arch y :
    localDomain (L.test i).V (D.component i).A.Z) = p
  rw [hy]
  have cancel {S T : Finset (Place F)} (e : S = T) (a : localDomain S (D.component i).A.Z) :
      (e.symm ▸ (e ▸ a : localDomain T (D.component i).A.Z) : localDomain S (D.component i).A.Z) = a := by
    subst T
    rfl
  exact cancel (L.places i) p

theorem geometric_injective (L : D.Level) : Function.Injective (geometric L) := by
  intro f g he
  funext i
  apply Subtype.ext
  funext p
  obtain ⟨y, rfl⟩ := localPoint_surjective L i p
  rw [← geometric_apply, ← geometric_apply, he]

end DiscreteDomain

namespace SourceProducts.TensorLevels
open DiscreteDomain RealizedComparison
variable {Lv : TransferLevels G} {E : Finset (Place F)} (H : TensorLevels D Lv E)
  (L : D.Level)

include H in
theorem atLevel_surjective (h : (coordinates Lv D.ζ).Fits L L.V) : Function.Surjective h.atLevel := by
  intro f
  obtain ⟨N, _, _, hn⟩ := H.cofinal L E
  obtain ⟨U, hu⟩ := threshold (RealizedLevels.coverage F G D.Z D.ζ Lv) H.arch ⟨N, hn⟩
    (AdelicDiscrete.extend L f)
  obtain ⟨M, hm, r, hc⟩ := H.cofinal L U
  let ht := fits D (fitsStatement F G D.Z D.ζ Lv) H.arch M
  obtain ⟨t, he⟩ := hu M M.V ht hm hc
  have hi (i : G.Index) : ∃ s, h.adelic s i = AdelicDiscrete.extend L f i := by
    obtain ⟨s, hs⟩ := h.restrict_component i ht r.le t f (congrFun he i)
    exact ⟨s, congrArg (L.test i).adelic hs⟩
  obtain ⟨s, hs⟩ := assemble h _ hi
  exact ⟨s, funext fun i => (L.test i).adelic_injective (congrFun hs i)⟩

include H in
theorem geometric_mem (f : L.Tests) :
    geometric L f ∈ (model Lv D.ζ L.arch).tests.space := by
  let h := fits D (fitsStatement F G D.Z D.ζ Lv) H.arch L
  obtain ⟨t, rfl⟩ := H.atLevel_surjective L h f
  rw [geometric_atLevel L Lv h t]
  exact (toHeight Lv D.ζ L.arch t).property

/-- The usual height-domain Hecke space realizes all projected tests and
each of its functions comes from a unique such test. -/
def heightEquiv : L.Tests ≃ₗ[ℂ] (model Lv D.ζ L.arch).tests.space :=
  LinearEquiv.ofBijective ((geometric L).codRestrict _ (H.geometric_mem L)) (by
    constructor
    · intro f g he
      exact geometric_injective L (congrArg Subtype.val he)
    · intro g
      obtain ⟨t, rfl⟩ := toHeight_surjective Lv D.ζ L.arch g
      let h := fits D (fitsStatement F G D.Z D.ζ Lv) H.arch L
      exact ⟨h.atLevel t, Subtype.ext (geometric_atLevel L Lv h t)⟩)

theorem heightEquiv_apply (f : L.Tests) : (H.heightEquiv L f).val = geometric L f := rfl

theorem heightEquiv_atLevel (h : (coordinates Lv D.ζ).Fits L L.V) (t : (Lv.tests D.ζ).At L.V) :
    H.heightEquiv L (h.atLevel t) = toHeight Lv D.ζ L.arch t :=
  Subtype.ext (geometric_atLevel L Lv h t)

end SourceProducts.TensorLevels
end Langlands.Stabilization.Ordinary.Spectral
