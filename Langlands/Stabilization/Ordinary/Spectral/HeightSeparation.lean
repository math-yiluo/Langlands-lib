import Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct
import Langlands.Stabilization.Ordinary.Spectral.SeparatedActions
import Langlands.Stabilization.Ordinary.Spectral.MixedKernels
import Langlands.Global.AdelicCentralPositiveHeightProof
import Langlands.Global.AdelicSubgroupUnimodularityProof

/-! Separating a place in a level group by compensating its height in the split centre. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.TraceFormula.Ordinary
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus

namespace Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct

open CentralFibre KernelRank

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

local notation "P" => PlacesPoints F G L.V
local notation "D" => Multiplicative (RealCharacterDual F G)

/-- A central lift at the given level of every real height. -/
theorem central_lift (hG : IsConnectedReductive G) (hV : ∀ w, Sum.inl w ∈ L.V) (d : D) :
    ∃ c : P, placesHeight F G L.V c = d ∧ ∀ g, Commute c g := by
  obtain ⟨T,j,hj⟩ := (splitComponentStatement F G hG).1
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hG hj
  let := characterRestrictionFiniteIndexStatement F G hG T j hj
  obtain ⟨I,hI,⟨e⟩⟩ := hj.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let z := logSection F G T j hi I e d
  have hf : AdelicGroupPoints.finite F G z = 1 :=
    RepresentationGrowth.finite_positivePointMap F T j hj.1.1.1 _
  have hz : ofInfinite F G (infinite F G z) = z := by
    rw [ofInfinite_eq_pair, ← hf, pair_projections]
  have hs : ofPlaces F G L.V (atPlaces F G L.V z) = z := by
    apply ext_atPlace F G
    intro v
    by_cases hv : v ∈ L.V
    · exact atPlace_ofPlaces F G L.V ⟨v,hv⟩ _
    rw [atPlace_ofPlaces_of_notMem F G L.V hv]
    cases v with
    | inl w => exact (hv (hV w)).elim
    | inr w => rw [← hz, atPlace_inr_ofInfinite]
  refine ⟨atPlaces F G L.V z,?_,fun g => ?_⟩
  · change characterLogHom F G (ofPlaces F G L.V (atPlaces F G L.V z)) = d
    rw [hs]
    exact characterLogHom_logSection F G T j hi I e d
  · have hc : Commute z (ofPlaces F G L.V g) := positivePointMap_commute F G T j hj.1.2 _ _
    have he := hc.map (atPlaces F G L.V).toMonoidHom
    change Commute (atPlaces F G L.V z) (atPlaces F G L.V (ofPlaces F G L.V g)) at he
    rwa [atPlaces_ofPlaces] at he

/-- An individual compact subgroup is already in the kernel of its contribution. -/
theorem compact_le (v : L.V) (H : Subgroup (PlaceGroupPoints F G v.val))
    (hc : IsCompact (H : Set (PlaceGroupPoints F G v.val))) : H ≤ localKernel L v := by
  let i := (ofPlaces F G L.V).toMonoidHom.comp
    (MonoidHom.mulSingle (fun w : L.V => PlaceGroupPoints F G w.val) v)
  have hi : Continuous i := (ofPlaces F G L.V).continuous.comp
    (continuous_mulSingle (A := fun w : L.V => PlaceGroupPoints F G w.val) v)
  exact fun x hx => characterLog_eq_zero_on_compactSubgroup F G (H.map i)
    (hc.image hi) ⟨x,hx,rfl⟩

variable (Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val))
    {X : Type*} (s : X → L.Domain)

local notation "K" => Factors.subgroup (L := L) Q

def onlyAt (v : L.V) (k : K) : K := by
  let w : P := Pi.mulSingle v (k.val.val v)
  have hh : placesHeight F G L.V w = 1 :=
    compact_le L v (Q v).H (Q v).compact (k.property v)
  have hd : w ∈ localDomain L.V A.Z := by
    change placesHeight F G L.V w ∈ (heights A.Z).toSubgroup
    rw [hh]
    exact Subgroup.one_mem _
  refine ⟨⟨w,hd⟩,fun t => ?_⟩
  change w t ∈ (Q t).H
  by_cases ht : t = v
  · subst t; simpa [w] using k.property v
  · simp [w,Pi.mulSingle_eq_of_ne ht]

private def point (x : X) (y : ∀ v, localKernel L v) : L.Domain := s x * ⟨_,inside L y⟩

variable (c : L.V → X → PlacesPoints F G L.V)
    (hc : ∀ v x, placesHeight F G L.V (c v x) = (contribution L v ((s x).val v))⁻¹)
    (hz : ∀ v x g, Commute (c v x) g)

include hc in
private theorem part_mem (v : L.V) (x : X) (z : localKernel L v) :
    (Pi.mulSingle v ((s x).val v * z.val) : P) * c v x ∈ localDomain L.V A.Z := by
  change placesHeight F G L.V ((Pi.mulSingle v ((s x).val v * z.val) : P) * c v x) ∈
    (heights A.Z).toSubgroup
  rw [map_mul, hc]
  change contribution L v ((s x).val v * z.val) * _ ∈ _
  rw [map_mul, show contribution L v z.val = 1 from z.property, mul_one, mul_inv_cancel]
  exact Subgroup.one_mem _

private def part (v : L.V) (x : X) : C(localKernel L v, L.Domain) where
  toFun z := ⟨(Pi.mulSingle v ((s x).val v * z.val) : P) * c v x,part_mem L s c hc v x z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_mulSingle (A := fun w : L.V => PlaceGroupPoints F G w.val) v).comp
      ((continuous_const (y := (s x).val v)).mul continuous_subtype_val)).mul
        (continuous_const (y := c v x))

include hz in
private theorem split_insert (v : L.V) (x : X) (y : ∀ v, localKernel L v) (z : localKernel L v) (k : K) :
    part L s c hc v x z * k.val * ((part L s c hc v x 1)⁻¹ * point L s x (Function.update y v 1)) =
      (k * (onlyAt L Q v k)⁻¹).val * point L s x (Function.update y v z) * (onlyAt L Q v k).val := by
  let a (t : localKernel L v) : P := Pi.mulSingle v ((s x).val v * t.val)
  let b : P := Pi.mulSingle v (k.val.val v)
  apply Subtype.ext
  change a z * c v x * k.val.val * ((a 1 * c v x)⁻¹ * (point L s x (Function.update y v 1)).val) =
    k.val.val * b⁻¹ * (point L s x (Function.update y v z)).val * b
  rw [mul_assoc (a z), (hz v x k.val.val).eq, ← mul_assoc (a z), mul_inv_rev,
    mul_assoc (c v x)⁻¹, mul_assoc (a z * k.val.val), mul_inv_cancel_left]
  funext t
  simp only [Pi.mul_apply, Pi.inv_apply, point, Subgroup.coe_mul, a, b]
  by_cases ht : t = v
  · subst t; simp
  · simp [Pi.mulSingle_eq_of_ne ht, Function.update_of_ne ht]

/-- Split a single coordinate inside the level group even for a section with
nontrivial individual heights. -/
theorem separated (hG : IsConnectedReductive G) (hV : ∀ w, Sum.inl w ∈ L.V) :
    Nonempty (SeparatedActions K (fun x (y : ∀ v, localKernel L v) => s x * (coordinates L y).val)) := by
  choose d hd hd' using fun (v : L.V) (x : X) =>
    central_lift L hG hV (contribution L v ((s x).val v))⁻¹
  refine ⟨{ single := onlyAt L Q
            other := fun v k => k * (onlyAt L Q v k)⁻¹
            left := part L s d hd
            right := fun v x y => (part L s d hd v x 1)⁻¹ * point L s x (Function.update y v 1)
            multiply := ?_
            insert := split_insert L Q s d hd hd' }⟩
  intro v x y z
  have h := split_insert L Q s d hd hd' v x y z 1
  have h1 : onlyAt L Q v 1 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change (Pi.mulSingle v 1 : P) = 1
    exact Pi.mulSingle_one v
  rw [h1, inv_one, mul_one, Subgroup.coe_one, one_mul, mul_one, mul_one] at h
  exact h

end Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct
