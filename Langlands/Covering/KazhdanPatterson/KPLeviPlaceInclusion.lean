import Langlands.Covering.KazhdanPatterson.KPTraceCoverData
import Langlands.Covering.KazhdanPatterson.BLSBlockFormulaProof
import Langlands.Covering.KazhdanPatterson.KPLevelNormalizedBruhat
import Langlands.Covering.KazhdanPatterson.KPMaximalAbelianSphericalFactors
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence
import Langlands.Covering.KazhdanPatterson.KPLeviSplitLevel

/-! # Block inclusions in the place coordinates of the adelic cover -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Filter IsDedekindDomain NumberField KTheory GeneralLinear WeilHilbertSymbol
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c)
  (v : NumberFieldPlace K)
local notation "F" => placeCompletion K v
local notation "H" => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v
local notation "A" => ↥(rootsOfUnity n K)

theorem place_degree_ne_zero : (n : F) ≠ 0 := by
  rw [← map_natCast (algebraMap K F),map_ne_zero_iff _ (RingHom.injective _)]
  exact Nat.cast_ne_zero.mpr (NeZero.ne n)

omit [NumberField K] [NeZero n] in
theorem coefficient_pow (a : rootsOfUnity n K) : a ^ n = 1 := Subtype.ext a.property

local notation "hn" => place_degree_ne_zero (n := n) v
local notation "ha" => coefficient_pow (K := K) (n := n)
local notation "S" X:arg => (KPTraceCoverData.datum X).localCocycle v
local notation "Q" X:arg t:arg => steinbergKPCocycle (KPTraceCoverData.hc X v) (KPTraceCoverData.ρ X v) n hn ha H t

/-- Switch from the local coordinates in the restricted product to the
Bruhat coordinates with the same global group of roots of unity. -/
def placeBruhat : (S C).Extension ≃* (Q C c).Extension :=
  kpLevelNormalizedBruhatEquiv (C.hc v) (C.ρ v) (C.s v) hn ha H c

@[simp] theorem placeBruhat_right (x : (S C).Extension) : (C.placeBruhat v x).right = x.right :=
  kpLevelNormalizedBruhatEquiv_right (C.hc v) (C.ρ v) (C.s v) hn ha H c x

@[simp] theorem placeBruhat_inl (a : rootsOfUnity n K) :
    C.placeBruhat v (inl (S C) a) = inl (Q C c) a :=
  kpLevelNormalizedBruhatEquiv_inl (C.hc v) (C.ρ v) (C.s v) hn ha H c a

variable (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c)
local notation "κ" => (fun i : Fin B.length => Q (X i) 0)
local notation "β" => blockLeviCocycle B κ H c

/-- The comparison cochain for the full Levi is one in Bruhat coordinates. -/
def placeLeviMap (hr : 0 < r) : NormalizedTwoCocycle.MapData β (Q C c) (MonoidHom.id A)
    (B.leviEmbedding F) where
  cochain _ := 1
  equivariant _ _ := rfl
  compatible g h := by
    change β (g,h) * 1 = 1 * 1 * (Q C c) (B.leviEmbedding F g,B.leviEmbedding F h)
    rw [mul_one,one_mul,one_mul]
    exact (blsBlockFormula_of_finiteCoefficients hr B (fun i => (X i).hc v) (C.hc v)
      (fun i => (X i).ρ v) (C.ρ v) n hn ha H c
      (fun a b => by rw [kpNumberFieldPlacePairing_swap hζ v a b,mul_inv_cancel])
      (fun i => (X i).hcoeff v) (C.hcoeff v) g h).symm

/-- One block in the common Bruhat model of the Levi. -/
def placeLeviFactor (i : Fin B.length) : (S (X i)).Extension →* (β).Extension where
  toFun x := ⟨((X i).placeBruhat v x).left, leviBlockInclusion B i ((X i).placeBruhat v x).right⟩
  map_one' := by rw [map_one]; exact NormalizedTwoCocycle.Extension.ext rfl (map_one _)
  map_mul' x y := by
    rw [map_mul]
    apply NormalizedTwoCocycle.Extension.ext
    · let a := (X i).placeBruhat v x
      let b := (X i).placeBruhat v y
      change a.left * b.left * (Q (X i) c) (a.right,b.right) = a.left * b.left *
        β (leviBlockInclusion B i a.right,leviBlockInclusion B i b.right)
      rw [blockLeviCocycle_single]
      apply congrArg (a.left * b.left * ·)
      exact congrFun (congrArg NormalizedTwoCocycle.toFun
        (steinbergKPCocycle_eq_twist_zero ((X i).hc v) ((X i).ρ v) hn ha H c)) (a.right,b.right)
    · exact map_mul (leviBlockInclusion B i) _ _

variable (hr : 0 < r)

/-- Inclusion of one place cover, expressed in the coordinates defining
the adelic restricted product. -/
def placeBlockInclusion (i : Fin B.length) : (S (X i)).Extension →* (S C).Extension :=
  (C.placeBruhat v).symm.toMonoidHom.comp
    ((C.placeLeviMap v B X hr).toMonoidHom.comp (placeLeviFactor v B X i))

@[simp] theorem placeBruhat_placeBlockInclusion (i : Fin B.length) (x : (S (X i)).Extension) :
    C.placeBruhat v (C.placeBlockInclusion v B X hr i x) =
      (C.placeLeviMap v B X hr).toMonoidHom (placeLeviFactor v B X i x) :=
  (C.placeBruhat v).apply_symm_apply _

@[simp] theorem placeBlockInclusion_right (i : Fin B.length) (x : (S (X i)).Extension) :
    (C.placeBlockInclusion v B X hr i x).right = ambientBlock B i x.right := by
  rw [← C.placeBruhat_right v,placeBruhat_placeBlockInclusion]
  exact congrArg (ambientBlock B i) ((X i).placeBruhat_right v x)

@[simp] theorem placeBlockInclusion_inl (i : Fin B.length) (a : rootsOfUnity n K) :
    C.placeBlockInclusion v B X hr i (inl (S (X i)) a) = inl (S C) a := by
  apply (C.placeBruhat v).injective
  rw [placeBruhat_placeBlockInclusion,placeBruhat_inl]
  have he : placeLeviFactor v B X i (inl (S (X i)) a) = inl β a := by
    change NormalizedTwoCocycle.Extension.mk (((X i).placeBruhat v (inl (S (X i)) a)).left)
      (leviBlockInclusion B i ((X i).placeBruhat v (inl (S (X i)) a)).right) = _
    rw [placeBruhat_inl]
    exact NormalizedTwoCocycle.Extension.ext rfl (map_one _)
  rw [he]
  exact (C.placeLeviMap v B X hr).toMonoidHom_inl a

theorem placeBlockInclusion_commute {i j : Fin B.length} (hij : i ≠ j)
    (x : (S (X i)).Extension) (y : (S (X j)).Extension)
    (hx : x.right ∈ determinantPowerSubgroup n (B.size i) F) :
    Commute (C.placeBlockInclusion v B X hr i x) (C.placeBlockInclusion v B X hr j y) := by
  have hc := blockLeviCover_commute_of_pow B κ H c (kpNumberFieldPlacePairing_swap hζ v) hij
    ((X i).placeBruhat v x).right ((X j).placeBruhat v y).right (placeLeviFactor v B X i x)
    (placeLeviFactor v B X j y) rfl rfl n ha (by rw [placeBruhat_right]; exact (mem_determinantPowerSubgroup _ _ _).mp hx)
  exact (hc.map (C.placeLeviMap v B X hr).toMonoidHom).map (C.placeBruhat v).symm

end Langlands.KazhdanPatterson.KPTraceCoverData
