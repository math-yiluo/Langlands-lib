import Langlands.Global.GeneralLinearResidualIntervalHeckeSpectrum
import Langlands.Representation.Unramified.UnramifiedTwistHecke

/-! # Interval Satake parameters as sums of twisted block spectra

The translated interval Satake multiset `intervalEigenvalues m d hsize a q s` multiplies every
entry of the parameter `a i` of interval `i` by the unimodular phase `q^{-i s_i}`
(`intervalPhase`). When each `a i` is a sum of scaled copies of one block spectrum, the
translated multiset is the sum of the block spectra scaled by the products of these phases with
the block scalars. Reindexed along a bijection between the blocks of the intervals and the blocks
of a block shape, this is the multiset of `twistedBlockSpectrum`. So the standard spherical Hecke
operators act on the spherical vectors of a smooth subquotient of the corresponding normalized
induction of twisted blocks by the standard Hecke scalars of the interval multiset.
-/

noncomputable section

open scoped BigOperators
open Langlands.Unramified

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k r : ℕ}

/-- The unimodular phase `exp(-i (log q) s_i) = q^{-i s_i}` of interval `i` at a point `s` of the
interval centre space. -/
def intervalPhase (m d : Fin k → ℕ) (q : ℝ) (s : IntervalCentreSpace m d) (i : Fin k) : ℂˣ :=
  Units.mk0 (Complex.exp (((-Real.log q * s.val i : ℝ) : ℂ) * Complex.I)) (Complex.exp_ne_zero _)

@[simp]
theorem coe_intervalPhase (m d : Fin k → ℕ) (q : ℝ) (s : IntervalCentreSpace m d) (i : Fin k) :
    (intervalPhase m d q s i : ℂ) = Complex.exp (((-Real.log q * s.val i : ℝ) : ℂ) * Complex.I) :=
  rfl

private theorem val_map_eq_sum {α β : Type*} (t : Finset α) (f : α → β) :
    t.val.map f = ∑ x ∈ t, ({f x} : Multiset β) := by
  rw [Finset.sum_eq_multiset_sum]
  exact (Multiset.sum_map_singleton (t.val.map f)).symm.trans (by rw [Multiset.map_map]; rfl)

/-- The translated interval multiset is the sum over the intervals of the entries of `a i`
multiplied by the phase of interval `i`. -/
theorem coe_intervalEigenvalues (m d : Fin k → ℕ) (hsize : ∑ i, m i * d i = r + 1)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ) (s : IntervalCentreSpace m d) :
    (intervalEigenvalues m d hsize a q s : Multiset ℂˣ) =
      ∑ i, ((Finset.univ : Finset (Fin (m i * d i))).val.map (a i)).map
        (fun w => w * intervalPhase m d q s i) := by
  change (Finset.univ : Finset (Σ i, Fin (m i * d i))).val.map
      (fun j => a j.1 j.2 * intervalPhase m d q s j.1) = _
  rw [val_map_eq_sum, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.map_map, val_map_eq_sum]
  rfl

/-- If each interval parameter `a i` is the sum of the block spectrum `E i` scaled by `b i j`,
`j < m i`, the translated interval multiset is the sum of the `E i` scaled by the products of the
interval phases with the `b i j`. -/
theorem coe_intervalEigenvalues_eq_sum_scale (m d : Fin k → ℕ) (hsize : ∑ i, m i * d i = r + 1)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ) (s : IntervalCentreSpace m d) {n : Fin k → ℕ}
    (E : ∀ i, Eigenvalues (n i)) (b : ∀ i, Fin (m i) → ℂˣ)
    (ha : ∀ i, ((Finset.univ : Finset (Fin (m i * d i))).val.map (a i) : Multiset ℂˣ) =
      ∑ j : Fin (m i), (Eigenvalues.scale (b i j) (E i) : Multiset ℂˣ)) :
    (intervalEigenvalues m d hsize a q s : Multiset ℂˣ) =
      ∑ i, ∑ j : Fin (m i),
        (Eigenvalues.scale (intervalPhase m d q s i * b i j) (E i) : Multiset ℂˣ) := by
  rw [coe_intervalEigenvalues]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha i, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.coe_mapAddMonoidHom]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Eigenvalues.scale, Sym.coe_map, Multiset.map_map, Function.comp_def]
  congr 1
  funext w
  ac_rfl

/-- **Reindexing by blocks.** Let `e` identify the pairs `(i, j)`, `j < m i`, with the blocks of a
block shape, let block `e (i, j)` carry a spectrum with the multiset of `E i` and the scalar
`u (e (i, j)) = q^{-i s_i} b i j`. Then the translated interval multiset is
`∑_β u β • sp β`. -/
theorem coe_intervalEigenvalues_eq_sum_blocks (m d : Fin k → ℕ) (hsize : ∑ i, m i * d i = r + 1)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ) (s : IntervalCentreSpace m d) {n : Fin k → ℕ}
    (E : ∀ i, Eigenvalues (n i)) (b : ∀ i, Fin (m i) → ℂˣ)
    (ha : ∀ i, ((Finset.univ : Finset (Fin (m i * d i))).val.map (a i) : Multiset ℂˣ) =
      ∑ j : Fin (m i), (Eigenvalues.scale (b i j) (E i) : Multiset ℂˣ))
    {l : ℕ} (e : (Σ i, Fin (m i)) ≃ Fin l) {nb : Fin l → ℕ} (sp : ∀ β, Eigenvalues (nb β))
    (u : Fin l → ℂˣ) (hu : ∀ i j, u (e ⟨i, j⟩) = intervalPhase m d q s i * b i j)
    (hsp : ∀ i j, (sp (e ⟨i, j⟩) : Multiset ℂˣ) = E i) :
    (intervalEigenvalues m d hsize a q s : Multiset ℂˣ) =
      ∑ β, (Eigenvalues.scale (u β) (sp β) : Multiset ℂˣ) := by
  rw [coe_intervalEigenvalues_eq_sum_scale m d hsize a q s E b ha,
    ← e.sum_comp (fun β => (Eigenvalues.scale (u β) (sp β) : Multiset ℂˣ))]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Eigenvalues.scale, Sym.coe_map, hu, hsp]

section Hecke

variable {p : ℕ} [Fact p.Prime] (F : PadicField p)

open Correspondence GeneralLinear UnramifiedTwistHecke

local instance intervalTwistedHeckeFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance intervalTwistedHeckeFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance intervalTwistedHeckeFieldLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance intervalTwistedHeckeGeneralLinearTopology (n : ℕ) :
    TopologicalSpace (GeneralLinear n F.Carrier) := F.canonicalGeneralLinearTopology n
local instance intervalTwistedHeckeGeneralLinearTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (GeneralLinear n F.Carrier) := F.canonicalGeneralLinearTopologicalGroup n
local instance intervalTwistedHeckeGeneralLinearT2 (n : ℕ) :
    T2Space (GeneralLinear n F.Carrier) :=
  F.canonicalGeneralLinearT2Space n
local instance intervalTwistedHeckeGeneralLinearMeasurable (n : ℕ) :
    MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance intervalTwistedHeckeGeneralLinearBorel (n : ℕ) :
    BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩

/-- **Hecke scalars of interval parameters on twisted block products.** Let the interval
parameters `a i` be sums of the spectra `E i` scaled by `b i j`, and let `e` identify the
blocks of the intervals with the blocks `β` of the block shape of sizes `nb β + 1`. Let the
block `e (i, j)` be an actual irreducible admissible representation `σ (e (i, j))` with
spherical spectrum of multiset `E i`, twisted by the unramified character of the determinant
with value `q^{-i s_i} b i j` at a uniformizer. Then every standard double-coset operator acts on
the spherical vectors of a smooth subquotient `π` of the normalized induction of these twisted
blocks by the standard Hecke scalar of the translated interval multiset
`intervalEigenvalues m d hsize a q s`. -/
theorem cornerAction_of_isSubquotientOf_eq_intervalEigenvalues
    (m d : Fin k → ℕ) (hsize : ∑ i, m i * d i = r + 1)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ) (s : IntervalCentreSpace m d) {n : Fin k → ℕ}
    (E : ∀ i, Eigenvalues (n i)) (b : ∀ i, Fin (m i) → ℂˣ)
    (ha : ∀ i, ((Finset.univ : Finset (Fin (m i * d i))).val.map (a i) : Multiset ℂˣ) =
      ∑ j : Fin (m i), (Eigenvalues.scale (b i j) (E i) : Multiset ℂˣ))
    {l : ℕ} (e : (Σ i, Fin (m i)) ≃ Fin l) (nb : Fin l → ℕ) (hnb : ∑ β, (nb β + 1) = r + 1)
    (σ : ∀ β, AutomorphicObject F (nb β).succPNat) (sp : ∀ β, Eigenvalues (nb β + 1))
    (hσ : ∀ β, HasSphericalSpectrum F (σ β) (sp β))
    (hsp : ∀ i j, (sp (e ⟨i, j⟩) : Multiset ℂˣ) = E i)
    (u : Fin l → ℂˣ) (hu : ∀ i j, u (e ⟨i, j⟩) = intervalPhase m d q s i * b i j)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W) (hπ : IsSmooth π)
    (hsub : IsSubquotientOf
      (F.canonicalNormalizedProductInduced ⟨l, fun β => nb β + 1, fun _ => Nat.succ_pos _, hnb⟩
        (fun β => twist
          (F.canonicalTopologicalData.determinantUnramifiedCharacter (nb β + 1) (u β))
          (σ β).obj.representation))
      π)
    (i : Fin (r + 2)) (v : fixedVectors π (sphericalSubgroup F r)) :
    (Hecke.cornerAction (sphericalHaar F r) π hπ (sphericalOpenSubgroup F r)
        (sphericalOpenSubgroup_isCompact F r) (standardHeckeElement F r i) v : W) =
      standardHeckeScalar F (intervalEigenvalues m d hsize a q s) i • (v : W) :=
  cornerAction_of_isSubquotientOf_twistedProductInduced_of_hasSphericalSpectrum F r l nb hnb σ sp
    hσ u π hπ hsub _
    (coe_intervalEigenvalues_eq_sum_blocks m d hsize a q s E b ha e sp u hu hsp) i v

end Hecke

end Langlands.Global.GeneralLinearResidual
