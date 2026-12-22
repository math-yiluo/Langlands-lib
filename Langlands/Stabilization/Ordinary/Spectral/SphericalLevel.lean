import Langlands.Stabilization.Ordinary.Spectral.LevelEnlargement
import Langlands.Stabilization.Spectral.AdelicSpectralLabel

/-! Comparing projected test levels with products of local spherical subgroups. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "B" => AdelicGroupPoints F G
local notation "Bf" => FiniteAdelicGroupPoints F G

namespace SphericalLevel

private def finiteInclusion : Bf →* awayPoints F G ∅ :=
  (ofFinite F G).toMonoidHom.codRestrict _ (fun b =>
    ⟨infinite_ofFinite F G b, fun _ h => False.elim (Finset.notMem_empty _ h)⟩)

private theorem continuous_finiteInclusion : Continuous (finiteInclusion (F := F) (G := G)) :=
  (ofFinite F G).continuous.subtype_mk _

variable (K : AdelicLevels F G)

/-- The product of the specified local opens at all finite places. -/
def finiteUnit : OpenSubgroup Bf :=
  (K.away ∅).openSubgroup.comap finiteInclusion continuous_finiteInclusion

private theorem ofFinite_finite (x : B) (hx : infinite F G x = 1) :
    ofFinite F G (finite F G x) = x := by
  apply (split F G).injective
  change (infinite F G _, finite F G _) = (infinite F G x, finite F G x)
  rw [infinite_ofFinite, finite_ofFinite, hx]

theorem compact_finiteUnit : IsCompact (finiteUnit K : Set Bf) := by
  have he : (finiteUnit K : Set Bf) = (fun a : awayPoints F G ∅ => finite F G a.val) ''
      ((K.away ∅).openSubgroup : Set (awayPoints F G ∅)) := by
    ext b
    constructor
    · intro h
      exact ⟨finiteInclusion b, h, finite_ofFinite F G b⟩
    · rintro ⟨a, ha, rfl⟩
      change finiteInclusion (finite F G a.val) ∈ (K.away ∅).openSubgroup
      have eq : finiteInclusion (finite F G a.val) = a :=
        Subtype.ext (ofFinite_finite a.val a.property.1)
      rwa [eq]
  rw [he]
  exact (K.away ∅).isCompact.image ((finite F G).continuous.comp continuous_subtype_val)

theorem mem_finiteUnit (b : Bf) : b ∈ finiteUnit K ↔
    ∀ v : FinitePlace F, atPlace F G (.inr v) (ofFinite F G b) ∈ K.L v := by
  have he : b ∈ finiteUnit K ↔ ofFinite F G b ∈
      CanonicalSelectedTrace.outside (G := G) K.L ∅ := by
    rw [← K.away_eq]
    constructor
    · exact fun h => ⟨finiteInclusion b, h, rfl⟩
    · rintro ⟨a, ha, hb⟩
      change finiteInclusion b ∈ (K.away ∅).subgroup
      rwa [show finiteInclusion b = a from Subtype.ext hb.symm]
  rw [he]
  exact ⟨fun h v => h.2.2 v (Finset.notMem_empty _), fun h =>
    ⟨infinite_ofFinite F G b, fun _ hv => False.elim (Finset.notMem_empty _ hv), fun v _ => h v⟩⟩

variable {V : Finset (Place F)}

theorem mem_outsideLevel (ha : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (k : awaySubgroup F G V) : k ∈ outsideLevel (finiteUnit K) V ↔
      ∀ v : FinitePlace F, atPlace F G (.inr v) k.val ∈ K.L v := by
  change finite F G k.val ∈ finiteUnit K ↔ _
  rw [mem_finiteUnit, ofFinite_away ha k]

/-- The subgroup used for spherical labels, viewed in the full adelic group,
is exactly the outside subgroup of the projected Hecke tests. -/
theorem map_outsideLevel (ha : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) :
    (outsideLevel (finiteUnit K) V).map (awaySubgroup F G V).subtype =
      CanonicalSelectedTrace.outside (G := G) K.L V.toRight := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, fun v hv => (mem_awaySubgroup F G V).mp k.property _
      (Finset.mem_toRight.mp hv), fun v _ => (mem_outsideLevel K ha k).mp hk v⟩
    exact (congrArg (infinite F G) (ofFinite_away ha k).symm).trans (infinite_ofFinite F G _)
  · intro hx
    have h : x ∈ awaySubgroup F G V := by
      rw [mem_awaySubgroup]
      rintro (w | v) hv
      · rw [← ofFinite_finite x hx.1, atPlace_inl_ofFinite]
      · exact hx.2.1 v (Finset.mem_toRight.mpr hv)
    refine ⟨⟨x, h⟩, (mem_outsideLevel K ha _).mpr ?_, rfl⟩
    intro v
    by_cases hv : v ∈ V.toRight
    · change atPlace F G (.inr v) x ∈ K.L v
      rw [hx.2.1 v hv]
      exact (K.L v).one_mem
    · exact hx.2.2 v hv

theorem eq_outsideLevel_iff (ha : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (H : Subgroup (awaySubgroup F G V)) : H = outsideLevel (finiteUnit K) V ↔
      H.map (awaySubgroup F G V).subtype = CanonicalSelectedTrace.outside (G := G) K.L V.toRight := by
  rw [← map_outsideLevel K ha]
  exact (Subgroup.map_injective (f := (awaySubgroup F G V).subtype)
    Subtype.val_injective).eq_iff.symm

/-- For product levels every inclusion of place sets is an enlargement. -/
theorem enlarges {A : CentralDatum F G} (L M : A.Level)
    (ha : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ L.V) (le : L.V ⊆ M.V)
    (hl : L.K = outsideLevel (finiteUnit K) L.V)
    (hm : M.K = outsideLevel (finiteUnit K) M.V) : Enlarges L M where
  le := le
  project k hk := by
    rw [hl, mem_outsideLevel K ha] at hk
    rw [hm, mem_outsideLevel K (fun w => le (ha w))]
    intro v
    by_cases hv : Sum.inr v ∈ M.V
    · rw [(mem_awaySubgroup F G M.V).mp (awayPart F G M.V k.val).property _ hv]
      exact (K.L v).one_mem
    · rw [atPlace_awayPart_of_notMem F G M.V hv]
      exact hk v
  embed k hk := by
    have h : k.val ∈ awaySubgroup F G L.V := (mem_awaySubgroup F G L.V).mpr fun v hv =>
      (mem_awaySubgroup F G M.V).mp k.property v (le hv)
    rw [hm] at hk
    rw [hl]
    exact ⟨⟨k.val, h⟩, hk, rfl⟩

end SphericalLevel
end Langlands.Stabilization.Ordinary.Spectral
