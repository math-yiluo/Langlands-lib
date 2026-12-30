import Langlands.Stabilization.Ordinary.RealizedDomains
import Langlands.Stabilization.Ordinary.RealizedUnits
import Langlands.Stabilization.Geometric.CentralHeightLift

/-! # Adelic enlargement of realized transfer tensors -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.TraceFormula.Ordinary CentralFibre
open Langlands.Stabilization.Ordinary.Spectral Langlands.Stabilization.Ordinary.RealizedTests

namespace Langlands.Stabilization.Ordinary.RealizedLevels

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {Lv : TransferLevels G} {i : G.Index}
  {A : CentralDatum F (G.component i).G} {L M : A.Level}

/-- The product of the characters on a finite tuple is the character of its
adelic insertion, with identity coordinates at every other place. -/
theorem character_ofPlaces (ζ : Z.Character) (S : Finset (Place F)) (t : Z.Points S) :
    letI : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
    ζ.character (ofPlaces F Z.Z.toGrp S (fun v => Z.toPlacePoints v.val (t v))) =
      ζ.onPlaces S t := by
  let _ : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  let r : Z.Points S →* PlacesPoints F Z.Z.toGrp S :=
    MonoidHom.pi fun v : S =>
      (Z.toPlacePoints v.val).comp (Pi.evalMonoidHom (fun u : S => Z.LocalPoints u.val) v)
  let c := ζ.character.toMonoidHom.comp ((ofPlaces F Z.Z.toGrp S).toMonoidHom.comp r)
  suffices c = ζ.onPlaces S from DFunLike.congr_fun this t
  apply MonoidHom.pi_ext
  intro v a
  have h : ofPlaces F Z.Z.toGrp S (fun u : S => Z.toPlacePoints u.val
      ((Pi.mulSingle v a : Z.Points S) u)) = ofPlace F Z.Z.toGrp v.val (Z.toPlacePoints v.val a) := by
    apply ext_atPlace F Z.Z.toGrp
    intro w
    by_cases hw : w ∈ S
    · let u : S := ⟨w, hw⟩
      change atPlace F _ u.val _ = atPlace F _ u.val _
      rw [atPlace_ofPlaces]
      by_cases e : u = v
      · rw [e, Pi.mulSingle_eq_same, atPlace_ofPlace_same]
      · rw [Pi.mulSingle_eq_of_ne e, map_one,
          atPlace_ofPlace_of_ne F _ v.val u.val (fun h => e (Subtype.ext h))]
    · rw [atPlace_ofPlaces_of_notMem F _ S hw,
        atPlace_ofPlace_of_ne F _ v.val w (fun h => hw (h.symm ▸ v.property))]
  change ζ.character (ofPlaces F Z.Z.toGrp S (fun u : S => Z.toPlacePoints u.val
    ((Pi.mulSingle v a : Z.Points S) u))) =
      ∏ u : S, ζ.localCharacter u.val ((Pi.mulSingle v a : Z.Points S) u)
  rw [h, Finset.prod_eq_single v]
  · rw [Pi.mulSingle_eq_same]; rfl
  · intro u _ he
    rw [Pi.mulSingle_eq_of_ne he, map_one]
  · exact fun hn => (hn (Finset.mem_univ v)).elim

private abbrev outsideVal (L : A.Level) (x : AdelicGroupPoints F (G.component i).G) : ℂ :=
  awayUnit L.K (awayCenter L.V A.Z) (A.ζ.comp (awayInclusion L.V A.Z))
    (awayPart F (G.component i).G L.V x)

private theorem loc_away {V : Finset (Place F)} {v : Place F} (hv : v ∉ V)
    (x : AdelicGroupPoints F (G.component i).G) :
    ((G.localization v).component i).atPlace (awayPart F (G.component i).G V x).val =
      ((G.localization v).component i).atPlace x := by
  apply toPlacePoints_injective ((G.localization v).component i)
  rw [toPlacePoints_atPlace, toPlacePoints_atPlace, atPlace_awayPart_of_notMem F (G.component i).G V hv]

private theorem loc_one {v : Place F} {x : AdelicGroupPoints F (G.component i).G}
    (hx : atPlace F (G.component i).G v x = 1) :
    ((G.localization v).component i).atPlace x = 1 := by
  apply toPlacePoints_injective ((G.localization v).component i)
  rw [toPlacePoints_atPlace, hx, map_one]

private theorem outside_support (hL : OutsideFits (coordinates Lv ζ) i L)
    (x : AdelicGroupPoints F (G.component i).G) (hx : outsideVal L x ≠ 0) :
    ∃ z : A.Z, z.val ∈ awaySubgroup F (G.component i).G L.V ∧ ∀ p : FinitePlace F, Sum.inr p ∉ L.V →
      ((G.localization (.inr p)).component i).atPlace x *
        (((G.localization (.inr p)).component i).atPlace z.val)⁻¹ ∈
          Lv.K (.inr p) ((G.localization (.inr p)).index i) := by
  obtain ⟨k, hk, w, hw, he⟩ := Set.mem_mul.mp (mem_mul_of_awayUnit_ne_zero hx)
  refine ⟨⟨w.val, hw⟩, w.property, fun p hp => ?_⟩
  change ((G.localization (.inr p)).component i).atPlace x *
        (((G.localization (.inr p)).component i).atPlace w.val)⁻¹ ∈ _
  rw [← loc_away hp x, ← he, Subgroup.coe_mul, map_mul, mul_inv_cancel_right]
  exact (hL k).mp hk p hp

private theorem outside_value (hL : OutsideFits (coordinates Lv ζ) i L)
    (x : AdelicGroupPoints F (G.component i).G) (z : A.Z) (hz : z.val ∈ awaySubgroup F (G.component i).G L.V)
    (hk : ∀ p : FinitePlace F, Sum.inr p ∉ L.V →
      ((G.localization (.inr p)).component i).atPlace x *
        (((G.localization (.inr p)).component i).atPlace z.val)⁻¹ ∈
          Lv.K (.inr p) ((G.localization (.inr p)).index i)) :
    outsideVal L x = (A.ζ z : ℂ)⁻¹ := by
  let w : awayCenter L.V A.Z := ⟨⟨z.val, hz⟩, z.property⟩
  have h : awayPart F (G.component i).G L.V x * w.val⁻¹ ∈ L.K := by
    apply (hL _).mpr
    intro p hp
    change ((G.localization (.inr p)).component i).atPlace
      ((awayPart F (G.component i).G L.V x).val * z.val⁻¹) ∈ Lv.K _ _
    rw [map_mul, map_inv, loc_away hp]
    exact hk p hp
  have he := awayUnit_mul (ζ := A.ζ.comp (awayInclusion L.V A.Z)) L.unramified h w
  rw [inv_mul_cancel_right] at he
  exact he

/-- Restricting an element of the matching centre gives an element of the
local torus image on the component. -/
theorem Matches.localPoints_mem_range (hA : Matches Z ζ i A) (S : Finset (Place F)) (z : A.Z) :
    localPoints i S z.val ∈ (Z.embedAt S (G.indices S i)).range := by
  obtain ⟨a, ha⟩ := hA.image.le z.property
  have he : localPoints i S z.val = G.restrictComponent S i (Z.embedAdeles i a) := by
    rw [ha]
    funext v
    let l := (G.localization v.val).component i
    apply toPlacePoints_injective l
    exact (toPlacePoints_atPlace l z.val).trans (l.placeEquiv.apply_symm_apply _).symm
  rw [he]
  exact Z.restrict_mem_range i S a

/-- A tuple on the local tori lifts to the matching centre with the same
character and trivial coordinates everywhere else. -/
theorem Matches.insert_localPoints (hA : Matches Z ζ i A) (S : Finset (Place F)) (t : Z.Points S) :
    ∃ z : A.Z, localPoints i S z.val = Z.embedAt S (G.indices S i) t ∧
      (∀ v ∉ S, atPlace F (G.component i).G v z.val = 1) ∧ (A.ζ z : ℂ) = (ζ.onPlaces S t : ℂ) := by
  let _ : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  let a := ofPlaces F Z.Z.toGrp S (fun v => Z.toPlacePoints v.val (t v))
  have ha : Z.embedAdeles i a ∈ A.Z := by rw [hA.image]; exact ⟨a, rfl⟩
  refine ⟨⟨_, ha⟩, ?_, ?_, (hA.character a ha).trans (congrArg Units.val (character_ofPlaces ζ S t))⟩
  · funext v
    let l := (G.localization v.val).component i
    apply toPlacePoints_injective l
    change l.toPlacePoints (l.atPlace (AdelicGroupPoints.map F _ _ (Z.embed i) a)) =
      l.toPlacePoints (rationalPoints.map
        ((Z.localTorus v.val).embed ((G.localization v.val).index i)) (t v))
    rw [toPlacePoints_atPlace, atPlace_map, (centralHeight Z).1 i v.val, show atPlace F _ v.val a = _
      from atPlace_ofPlaces F _ S v _]
  · intro v hv
    change atPlace F (G.component i).G v (AdelicGroupPoints.map F _ _ (Z.embed i) a) = 1
    rw [atPlace_map, show atPlace F _ v a = 1 from atPlace_ofPlaces_of_notMem F _ S hv _, map_one]

open LocalLabels

private theorem units_support {S : Finset (Place F)}
    (hfin : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∉ S)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ S → (Lv.tests ζ).Good p)
    (y : G.ComponentPoints S (G.indices S i))
    (hu : (ofLevels Lv ζ).units S ⟨G.indices S i, y⟩ ≠ 0) :
    ∃ t : Z.Points S, ∀ v : S, y v * (Z.embedAt S (G.indices S i) t v)⁻¹ ∈
      Lv.K v.val (G.indices S i v) := by
  have hloc : ∀ v : ↥S, ∃ a : Z.LocalPoints v.val,
      y v * (rationalPoints.map ((Z.localTorus v.val).embed (G.indices S i v)) a)⁻¹ ∈
        Lv.K v.val (G.indices S i v) := by
    intro v
    have hn : (ofLevels Lv ζ).unitAt v.val (G.indices S i v) (y v) ≠ 0 :=
      fun he => hu (Finset.prod_eq_zero (Finset.mem_univ v) he)
    rcases v with ⟨w | p, hp⟩
    · exact absurd hp (hfin w)
    · let B := Lv.tests ζ (.inr p)
      let j := (G.localization (.inr p)).index i
      obtain ⟨a, ha⟩ := (((Lv.tests ζ).unit_spec (hg p hp)) j).2 (y ⟨_, hp⟩) hn
      refine ⟨a⁻¹, ?_⟩
      let b : (B.C j).points := y ⟨_, hp⟩
      change b * (B.embed j a⁻¹)⁻¹ ∈ B.K j
      rw [map_inv, inv_inv, ← (B.central j a _).eq]
      exact ha
  choose t ht using hloc
  exact ⟨t, ht⟩

private theorem units_formula {S : Finset (Place F)}
    (hfin : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∉ S)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ S → (Lv.tests ζ).Good p)
    (y : G.ComponentPoints S (G.indices S i)) (t : Z.Points S)
    (ht : ∀ v : S, y v * (Z.embedAt S (G.indices S i) t v)⁻¹ ∈ Lv.K v.val (G.indices S i v)) :
    (ofLevels Lv ζ).units S ⟨G.indices S i, y⟩ = (ζ.onPlaces S t : ℂ)⁻¹ := by
  have he := units_value Lv ζ S hfin hg (G.indices S i)
    (y * (Z.embedAt S (G.indices S i) t)⁻¹) ht t
  rwa [inv_mul_cancel_right] at he

/-- The omitted unit of the smaller level factors as the product of the
new finite units and the omitted unit of the larger level. -/
theorem units_mul_outside (hA : Matches Z ζ i A) (h : L.V ⊆ M.V)
    (harch : ∀ w, Sum.inl w ∈ L.V) (hL : OutsideFits (coordinates Lv ζ) i L)
    (hM : OutsideFits (coordinates Lv ζ) i M)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ M.V → Sum.inr p ∉ L.V → (Lv.tests ζ).Good p)
    (x : AdelicGroupPoints F (G.component i).G) :
    (ofLevels Lv ζ).units (M.V \ L.V) ⟨G.indices (M.V \ L.V) i, localPoints i (M.V \ L.V) x⟩ *
      outsideVal M x = outsideVal L x := by
  let S := M.V \ L.V
  have hfin : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∉ S :=
    fun w hw => (Finset.mem_sdiff.mp hw).2 (harch w)
  have hgood : ∀ p : FinitePlace F, Sum.inr p ∈ S → (Lv.tests ζ).Good p :=
    fun p hp => hg p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
  let y := localPoints i S x
  let u := (ofLevels Lv ζ).units S ⟨G.indices S i, y⟩
  change u * outsideVal M x = outsideVal L x
  by_cases hzero : u * outsideVal M x = 0
  · rw [hzero]
    symm
    by_contra hn
    obtain ⟨z, -, hk⟩ := outside_support hL x hn
    -- Project the central factor off the larger level and restrict it to the new places.
    let w : A.Z := ⟨(awayPart F (G.component i).G M.V z.val).val,
      A.Z.mul_mem (A.Z.inv_mem (M.split z.val z.property)) z.property⟩
    have hw : outsideVal M x = (A.ζ w : ℂ)⁻¹ := by
      apply outside_value hM x w (awayPart F (G.component i).G M.V z.val).property
      intro p hp
      change ((G.localization (.inr p)).component i).atPlace x *
        (((G.localization (.inr p)).component i).atPlace
          (awayPart F (G.component i).G M.V z.val).val)⁻¹ ∈ _
      rw [loc_away hp]
      exact hk p (fun he => hp (h he))
    obtain ⟨t, ht⟩ := hA.localPoints_mem_range S z
    have hu : u = (ζ.onPlaces S t : ℂ)⁻¹ := by
      apply units_formula hfin hgood y t
      rw [ht]
      rintro ⟨a | p, hp⟩
      · exact absurd hp (hfin a)
      · exact hk p (Finset.mem_sdiff.mp hp).2
    rw [hu, hw] at hzero
    exact mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (inv_ne_zero (Circle.coe_ne_zero _)) hzero
  obtain ⟨t, ht⟩ := units_support hfin hgood y (left_ne_zero_of_mul hzero)
  obtain ⟨w, hw, hk⟩ := outside_support hM x (right_ne_zero_of_mul hzero)
  obtain ⟨z, hzt, hz, hχ⟩ := hA.insert_localPoints S t
  -- The two central factors have disjoint sets of possibly nonidentity coordinates.
  have hzw : (z * w).val ∈ awaySubgroup F (G.component i).G L.V := by
    apply (mem_awaySubgroup F (G.component i).G L.V).mpr
    intro v hv
    rw [Subgroup.coe_mul, map_mul, hz v (fun he => (Finset.mem_sdiff.mp he).2 hv),
      (mem_awaySubgroup F (G.component i).G M.V).mp hw v (h hv), one_mul]
  have hold : outsideVal L x = (A.ζ (z * w) : ℂ)⁻¹ := by
    apply outside_value hL x (z * w) hzw
    intro p hp
    rw [Subgroup.coe_mul, map_mul]
    by_cases hm : Sum.inr p ∈ M.V
    · rw [loc_one ((mem_awaySubgroup F (G.component i).G M.V).mp hw _ hm), mul_one]
      rw [← hzt] at ht
      exact ht ⟨_, Finset.mem_sdiff.mpr ⟨hm, hp⟩⟩
    · rw [loc_one (hz (.inr p) (fun he => hm (Finset.mem_sdiff.mp he).1)), one_mul]
      exact hk p hm
  have hu : u = (ζ.onPlaces S t : ℂ)⁻¹ := units_formula hfin hgood y t ht
  rw [hu, outside_value hM x w hw hk, hold, map_mul, Circle.coe_mul, hχ, mul_inv]

/-- The outside factor enforces the local height condition. On this support,
the insertion used in `level` recovers every retained coordinate. -/
theorem extend_level_apply (Lv : TransferLevels G) (ζ : Z.Character) (L : A.Level)
    (harch : ∀ w, Sum.inl w ∈ L.V) (f : (Lv.tests ζ).At L.V) (x : domain A.Z) :
    extend L.V A.Z L.K A.ζ (level (coordinates Lv ζ) i L f) x =
      (ofLevels Lv ζ).points harch f ⟨G.indices L.V i, localPoints i L.V x.val⟩ *
        outsideVal L x.val := by
  rw [extend_apply]
  by_cases hu : outsideVal L x.val = 0
  · rw [hu, mul_zero]
    exact mul_eq_zero_of_right _ hu
  let q := (productEquiv L.V A.Z).symm x
  have hx : atPlaces F (G.component i).G L.V x.val ∈ localDomain L.V A.Z :=
    fst_mem_heightSubgroup (fun _ hk => awayHeight_eq_one_of_compact F (G.component i).G L.V L.K L.compact hk)
      (awayCenter_mem L.V A.Z) (x := q.val) q.property (mem_mul_of_awayUnit_ne_zero hu)
  rw [extendByZero_of_mem _ hx, level_eq_pointEval i Lv ζ L harch]
  have he : localPoints i L.V (ofPlaces F (G.component i).G L.V (atPlaces F (G.component i).G L.V x.val)) =
      localPoints i L.V x.val := by
    funext v
    apply toPlacePoints_injective ((G.localization v.val).component i)
    let l := (G.localization v.val).component i
    exact (toPlacePoints_atPlace l _).trans
      ((atPlace_ofPlaces F (G.component i).G L.V v (atPlaces F (G.component i).G L.V x.val)).trans
        (toPlacePoints_atPlace l x.val).symm)
  exact congrArg (fun y => (ofLevels Lv ζ).pointEval harch (G.indices L.V i) y f *
    outsideVal L x.val) he

/-- Enlarging a tensor by the local unit tests preserves its adelic realization. -/
theorem enlargement (F : Type) [Field F] [NumberField F] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (Lv : TransferLevels G) :
    EnlargementStatement F G Z ζ Lv := by
  intro i A hA L M h harch hL hM hg f
  funext x
  rw [extend_level_apply Lv ζ M (fun w => h (harch w)), extend_level_apply Lv ζ L harch,
    LocalLabels.points_transition _ h harch, mul_assoc]
  exact congrArg ((ofLevels Lv ζ).points harch f ⟨G.indices L.V i, localPoints i L.V x.val⟩ * ·)
    (units_mul_outside hA h harch hL hM hg x.val)

end Langlands.Stabilization.Ordinary.RealizedLevels
