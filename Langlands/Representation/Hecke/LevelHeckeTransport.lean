import Langlands.Shimura.LevelHeckeAlgebra

/-! # Transport of level Hecke algebras

A multiplicative equivalence carrying one subgroup to another transports invariant
finitely supported coset functions and their convolution.
-/

noncomputable section

open Langlands.Induction

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

variable {G H : Type*} [Group G] [Group H]
variable {K : Subgroup G} {L : Subgroup H}
variable (e : G ≃* H) (he : K.map e.toMonoidHom = L)

private def quotientCongr : G ⧸ K ≃ H ⧸ L :=
  Quotient.congr e.toEquiv fun a b => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change _ ↔ (e a)⁻¹ * e b ∈ L
    rw [← map_inv, ← map_mul, ← he]
    exact (Subgroup.mem_map_iff_mem e.injective).symm

private theorem quotientCongr_mk (g : G) :
    quotientCongr e he (g : G ⧸ K) = (e g : H ⧸ L) := rfl

private theorem quotientCongr_smul (g : G) (q : G ⧸ K) :
    quotientCongr e he (g • q) = e g • quotientCongr e he q := by
  induction q using QuotientGroup.induction_on with
  | H a => simp only [MulAction.Quotient.smul_mk, smul_eq_mul, quotientCongr_mk, map_mul]

variable (R : Type*) [CommRing R]

private def cosetCongr : (G ⧸ K →₀ R) ≃ₗ[R] (H ⧸ L →₀ R) :=
  Finsupp.domLCongr (quotientCongr e he)

private theorem cosetCongr_apply (a : G ⧸ K →₀ R) (q : H ⧸ L) :
    cosetCongr e he R a q = a ((quotientCongr e he).symm q) := rfl

private theorem permRep_cosetCongr (g : G) (a : G ⧸ K →₀ R) :
    permRep R L (e g) (cosetCongr e he R a) = cosetCongr e he R (permRep R K g a) := by
  ext q
  obtain ⟨p, rfl⟩ := (quotientCongr e he).surjective q
  simp only [permRep, permutation_apply, cosetCongr_apply, ← map_inv, ← quotientCongr_smul,
    Equiv.symm_apply_apply]

private def heckeCongrLinear : LevelHeckeAlgebra R K ≃ₗ[R] LevelHeckeAlgebra R L :=
  (cosetCongr e he R).ofSubmodules (fixedVectors (permRep R K) K)
    (fixedVectors (permRep R L) L) (by
      ext b
      constructor
      · rintro ⟨a, ha, rfl⟩ k
        have hk : (k : H) ∈ K.map e.toMonoidHom := he.symm ▸ k.2
        obtain ⟨g, hg, hgk⟩ := Subgroup.mem_map.mp hk
        change permRep R L (k : H) (cosetCongr e he R a) = cosetCongr e he R a
        rw [← show e g = k.1 from hgk, permRep_cosetCongr]
        exact congrArg (cosetCongr e he R) (ha ⟨g, hg⟩)
      · intro hb
        obtain ⟨a, rfl⟩ := (cosetCongr e he R).surjective b
        refine ⟨a, ?_, rfl⟩
        intro k
        apply (cosetCongr e he R).injective
        have hk : e k.1 ∈ L := he ▸ Subgroup.mem_map_of_mem e.toMonoidHom k.2
        change cosetCongr e he R (permRep R K k.1 a) = cosetCongr e he R a
        rw [← permRep_cosetCongr]
        exact hb ⟨e k.1, hk⟩)

variable {R}

/-- Fixed vectors for a level and for its image under the group equivalence have the
same underlying vectors. -/
def fixedVectorsOfEquiv {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : Representation R H V) (v : fixedVectors (ρ.comp e.toMonoidHom) K) : fixedVectors ρ L :=
  ⟨v.1, fun l => by
    have hl : (l : H) ∈ K.map e.toMonoidHom := he.symm ▸ l.2
    obtain ⟨k, hk, hkl⟩ := Subgroup.mem_map.mp hl
    change ρ l.1 v.1 = v.1
    rw [← show e k = l.1 from hkl]
    exact v.property ⟨k, hk⟩⟩

private theorem heckeCongrLinear_smul {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : Representation R H V) (a : LevelHeckeAlgebra R K)
    (v : fixedVectors (ρ.comp e.toMonoidHom) K) :
    ((heckeCongrLinear e he R a) • fixedVectorsOfEquiv e he ρ v).1 = (a • v).1 := by
  change Finsupp.linearCombination R (cosetVector ρ (fixedVectorsOfEquiv e he ρ v))
      (Finsupp.equivMapDomain (quotientCongr e he) a.1) =
    Finsupp.linearCombination R (cosetVector (ρ.comp e.toMonoidHom) v) a.1
  rw [Finsupp.linearCombination_equivMapDomain]
  apply congrArg (fun f => Finsupp.linearCombination R f a.1)
  funext q
  induction q using QuotientGroup.induction_on with
  | H g => rfl

variable (R)

/-- Reindexing coset functions along a group equivalence induces an algebra equivalence
of the corresponding level Hecke algebras. -/
def levelHeckeCongr : LevelHeckeAlgebra R K ≃ₐ[R] LevelHeckeAlgebra R L :=
  AlgEquiv.ofLinearEquiv (heckeCongrLinear e he R)
    (by
      apply Subtype.ext
      change cosetCongr e he R (Finsupp.single _ 1) = Finsupp.single _ 1
      simp only [cosetCongr, Finsupp.domLCongr_single, quotientCongr_mk, map_one])
    (by
      intro a b
      apply Subtype.ext
      let E := cosetCongr e he R
      let ρ := permRep R L
      let v : fixedVectors (ρ.comp e.toMonoidHom) K :=
        ⟨E b.1, fun k => by
          change permRep R L (e k.1) (E b.1) = E b.1
          rw [permRep_cosetCongr e he]
          exact congrArg E (b.property k)⟩
      have h := heckeCongrLinear_smul e he ρ a v
      refine Eq.trans ?_ h.symm
      change E (a * b).1 = (a • v).1
      change E (Finsupp.linearCombination R (cosetVector (permRep R K)
        (show fixedVectors (permRep R K) K from b)) a.1) =
          Finsupp.linearCombination R (cosetVector (ρ.comp e.toMonoidHom) v) a.1
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
      refine Finset.sum_congr rfl fun q _ => congrArg (a.1 q • ·) ?_
      induction q using QuotientGroup.induction_on with
      | H g => exact (permRep_cosetCongr e he R g b.1).symm)

variable {R}

/-- Transport is compatible with the action on the identified fixed-vector spaces. -/
theorem levelHeckeCongr_smul {V : Type*} [AddCommGroup V] [Module R V] (ρ : Representation R H V)
    (a : LevelHeckeAlgebra R K) (v : fixedVectors (ρ.comp e.toMonoidHom) K) :
    (levelHeckeCongr e he R a • fixedVectorsOfEquiv e he ρ v).1 = (a • v).1 :=
  heckeCongrLinear_smul e he ρ a v

@[simp] theorem levelHeckeCongr_apply_mk (a : LevelHeckeAlgebra R K) (g : G) :
    (levelHeckeCongr e he R a).1 (e g : H ⧸ L) = a.1 (g : G ⧸ K) := by
  change cosetCongr e he R a.1 (e g : H ⧸ L) = _
  rw [cosetCongr_apply, ← quotientCongr_mk e he, Equiv.symm_apply_apply]

open Classical in
/-- Transport carries a double coset indicator to the corresponding indicator. -/
theorem levelHeckeCongr_doubleCoset [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] [IsTopologicalGroup H] (J : CompactOpenLevel G) (J' : CompactOpenLevel H)
    (hJ : J.subgroup.map e.toMonoidHom = J'.subgroup) (g : G) :
    levelHeckeCongr e hJ R (doubleCoset J g) = doubleCoset J' (e g) := by
  apply Subtype.ext
  ext q
  induction q using QuotientGroup.induction_on with
  | H y =>
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [levelHeckeCongr_apply_mk]
    change (heckeElement R J J g).1 (x : G ⧸ J.subgroup) =
      (heckeElement R J' J' (e g)).1 (e x : H ⧸ J'.subgroup)
    rw [heckeElement_apply, heckeElement_apply]
    have h : (x : G ⧸ J.subgroup) ∈ MulAction.orbit J.subgroup (g : G ⧸ J.subgroup) ↔
        (e x : H ⧸ J'.subgroup) ∈ MulAction.orbit J'.subgroup (e g : H ⧸ J'.subgroup) := by
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨⟨e k.1, hJ ▸ Subgroup.mem_map_of_mem e.toMonoidHom k.2⟩, ?_⟩
        have hx := congrArg (quotientCongr e hJ) hk
        simpa only [MulAction.subgroup_smul_def, quotientCongr_smul, quotientCongr_mk] using hx
      · rintro ⟨k, hk⟩
        have hmem : (k : H) ∈ J.subgroup.map e.toMonoidHom := hJ.symm ▸ k.2
        obtain ⟨l, hl, hlk⟩ := Subgroup.mem_map.mp hmem
        refine ⟨⟨l, hl⟩, (quotientCongr e hJ).injective ?_⟩
        simpa only [MulAction.subgroup_smul_def, quotientCongr_smul, quotientCongr_mk,
          show e l = k.1 from hlk] using hk
    simp only [h]

end Langlands.Shimura.LevelHecke
