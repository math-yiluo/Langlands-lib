import Langlands.Covering.KazhdanPatterson.KPLeviScalarSplitting
import Langlands.Covering.KazhdanPatterson.KPUnitChamberDescent

/-! # Localized Levi blocks and split orbital terms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape scalar)
open CharZeroLocalField (residueChar)
open Filter _root_.Topology
open scoped Classical

variable {r n : ℕ} {c : ℤ} {K F : Type} [Field K] [Field F] {B : BlockShape r}

namespace ScalarSplitting
variable (S : ScalarSplitting B)

private def resize {d d' : ℕ} (h : d = d') (y : GeneralLinear d F) : GeneralLinear d' F := h ▸ y

/-- Apply a field homomorphism to the blocks used by one factor. -/
def localBlock (j : Fin S.length) (ι : K →+* F) (x : B.Levi K) : (S.P j).Levi F :=
  fun k => resize (S.size_eq j k) (Matrix.GeneralLinearGroup.map ι (x (S.block j k)))

theorem localBlock_pow (j : Fin S.length) (ι : K →+* F) (x : B.Levi K) (n : ℕ) :
    S.localBlock j ι (x ^ n) = S.localBlock j ι x ^ n := by
  have h {d d' : ℕ} (hd : d = d') (y : GeneralLinear d K) :
      resize hd (Matrix.GeneralLinearGroup.map ι (y ^ n)) =
        resize hd (Matrix.GeneralLinearGroup.map ι y) ^ n := by
    subst d'
    exact map_pow _ _ _
  exact funext fun k => h (S.size_eq j k) _

theorem localBlock_translate [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (j : Fin S.length) (ι : K →+* F) (x : B.Levi K) (a : Fin B.length → rootsOfUnity n K) :
    S.localBlock j ι (translate B x a) = translate (S.P j) (S.localBlock j ι x)
      (fun k => KTheory.rootsOfUnityEquivOfRingHom ι hζ (a (S.block j k))) := by
  have h {d d' : ℕ} (hd : d = d') (y : GeneralLinear d K) (u : rootsOfUnity n K) :
      resize hd (Matrix.GeneralLinearGroup.map ι (scalar u.val * y)) =
        scalar (KTheory.rootsOfUnityEquivOfRingHom ι hζ u).val *
          resize hd (Matrix.GeneralLinearGroup.map ι y) := by
    subst d'
    have he : (KTheory.rootsOfUnityEquivOfRingHom ι hζ u).val = Units.map ι.toMonoidHom u.val :=
      Units.ext (KTheory.coe_rootsOfUnityEquivOfRingHom_apply ι hζ u)
    rw [map_mul, he, GeneralLinear.scalar, Matrix.GeneralLinearGroup.map_scalar]
    rfl
  exact funext fun k => h (S.size_eq j k) (x (S.block j k)) (a (S.block j k))

end ScalarSplitting

/-- A linear orbital function with a specified covering value at a single power.
The sum uses the indicated pivot for the local diagonal quotient. -/
structure MatchedOrbitalFactor (n : ℕ) {B : BlockShape r} (i : Fin B.length) (x : B.Levi F) where
  linear : B.Levi F → ℂ
  covered : ℂ
  diagonal : ∀ y (z : rootsOfUnity n F), linear (translate B y (fun _ => z)) = linear y
  match_sum : ∑' a : relativeRoots B i n F, linear (translate B x a.val) = covered

variable [NeZero n]
namespace MatchedOrbitalFactor
variable {i : Fin B.length} {x : B.Levi F}

omit [NeZero n] in
theorem div (T : MatchedOrbitalFactor n i x) (a : Fin B.length → rootsOfUnity n F)
    (z : rootsOfUnity n F) :
    T.linear (translate B x (fun k => a k / z)) = T.linear (translate B x a) := by
  rw [← T.diagonal (translate B x a) z⁻¹]
  unfold translate
  rw [← mul_assoc, ← map_mul]
  congr 3
  funext k
  change (a k / z).val = (z⁻¹ * a k).val
  rw [div_eq_mul_inv, mul_comm]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

/-- The quotient integral for the tame unit gives a factor at a primary element. -/
def of_unit (T : UnitOrbitData n c B x) (ho : Odd n) (hn : n.Coprime (residueChar F))
    (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
    (hx : KPPrimaryLevi B x) (i : Fin B.length) : MatchedOrbitalFactor n i x :=
  ⟨T.linear, T.covered, T.linear_diagonal, (T.comparison ho hn hζ h1 hx i).tsum_eq⟩

/-- The linear orbital functions may instead be obtained as limits of chamber sums. -/
def of_limit (U : B.Levi F → ℂ) (V : ℂ)
    (hu : ∀ y (z : rootsOfUnity n F), U (translate B y (fun _ => z)) = U y)
    {l : Filter Fˣ} [l.NeBot] {f : Fˣ → relativeRoots B i n F → ℂ} {g : Fˣ → ℂ}
    (ho : Odd n) (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) (hx : KPPrimaryLevi B x) (hl : l ≤ cofinite)
    (hd : ∀ᶠ t in l, Separated B (scalarRay B t x ^ n) → HasUnitDescent n c i x t (f t) (g t))
    (hf : ∀ b, Tendsto (fun t => f t b) l (𝓝 (U (translate B x b.val))))
    (hg : Tendsto g l (𝓝 V)) : MatchedOrbitalFactor n i x :=
  ⟨U,V,hu,HasUnitDescent.compare_limits ho hn hζ h1 hx hl hd hf hg⟩

end MatchedOrbitalFactor

/-- One term in the splitting formula, with its common numerical coefficient. -/
structure SplitOrbitalTerm (n : ℕ) {B : BlockShape r} (x : B.Levi K) where
  S : ScalarSplitting B
  L : Fin S.length → Type
  [fields : ∀ j, Field (L j)]
  ι : ∀ j, K →+* L j
  factor : ∀ j, MatchedOrbitalFactor n (S.pivot j) (S.localBlock j (ι j) x)
  coeff : ℂ

attribute [local instance] SplitOrbitalTerm.fields
namespace SplitOrbitalTerm
variable {x : B.Levi K} (T : SplitOrbitalTerm n x)

def linear (y : B.Levi K) : ℂ := T.coeff * ∏ j, (T.factor j).linear (T.S.localBlock j (T.ι j) y)

def covered : ℂ := T.coeff * ∏ j, (T.factor j).covered

theorem diagonal (hζ : (primitiveRoots n K).Nonempty) (y : B.Levi K) (z : rootsOfUnity n K) :
    T.linear (translate B y (fun _ => z)) = T.linear y := by
  unfold linear
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [T.S.localBlock_translate hζ, (T.factor j).diagonal]

theorem relative (hζ : (primitiveRoots n K).Nonempty) (i : Fin B.length) :
    ∑' b : relativeRoots B i n K, T.linear (translate B x b.val) = T.covered := by
  simp only [linear, T.S.localBlock_translate hζ, tsum_mul_left, covered]
  congr 1
  refine (T.S.tsum_localize i T.ι hζ (fun j a => (T.factor j).linear
    (translate (T.S.P j) (T.S.localBlock j (T.ι j) x) a)) (fun j => (T.factor j).div)).trans ?_
  exact Finset.prod_congr rfl fun j _ => (T.factor j).match_sum

end SplitOrbitalTerm

/-- Both orbital values are expanded with the same coefficients and local
factors, with the linear expansion valid on the entire block scalar orbit. -/
def HasSplitMatch (n : ℕ) {B : BlockShape r} (x : B.Levi K) (I : KPLeviClass B K → ℂ) (W : ℂ) : Prop :=
  ∃ (m : ℕ) (T : Fin m → SplitOrbitalTerm n x),
    (∀ a : Fin B.length → rootsOfUnity n K,
      I (mk B (translate B x a)) = ∑ j, (T j).linear (translate B x a)) ∧
    W = ∑ j, (T j).covered

namespace HasSplitMatch
variable {x : B.Levi K} {I : KPLeviClass B K → ℂ} {W : ℂ}

theorem diagonal (h : HasSplitMatch n x I W) (hζ : (primitiveRoots n K).Nonempty)
    (z : rootsOfUnity n K) : I (mk B (translate B x (fun _ => z))) = I (mk B x) := by
  obtain ⟨m,T,hT,_⟩ := h
  have h0 := hT (fun _ => 1)
  have he : translate B x (fun _ => (1 : rootsOfUnity n K)) = x := by
    change B.blockScalarLevi K 1 * x = x
    rw [map_one, one_mul]
  rw [he] at h0
  rw [hT, h0]
  exact Finset.sum_congr rfl fun j _ => (T j).diagonal hζ x z

theorem relative (h : HasSplitMatch n x I W) (hζ : (primitiveRoots n K).Nonempty)
    (i : Fin B.length) : ∑' b : relativeRoots B i n K, I (mk B (translate B x b.val)) = W := by
  let : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  obtain ⟨m,T,hT,rfl⟩ := h
  simp only [hT, tsum_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [tsum_fintype] using (T j).relative hζ i

end HasSplitMatch
end Langlands.KazhdanPatterson.KPLeviClass
