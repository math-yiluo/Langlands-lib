import Langlands.BushnellKutzko.LayerReductionTransport
import Langlands.BushnellKutzko.LatticeChainLayerIntertwining
import Langlands.BushnellKutzko.LatticeChainLayerLift

/-! # Comparison of layers for a common simple character -/

noncomputable section

open IsLocalRing

namespace Langlands.BushnellKutzko

private def translatedIndex {e : ℕ} (he : 0 < e) (d : ℤ) (i : Fin e) : Fin e :=
  ⟨(((i : ℕ) : ℤ) + d).natMod e, Int.natMod_lt he.ne'⟩

private theorem translatedIndex_coe {e : ℕ} (he : 0 < e) (d : ℤ) (i : Fin e) :
    ((translatedIndex he d i : ℕ) : ℤ) = (((i : ℕ) : ℤ) + d) % e :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast he.ne'))

private theorem translatedIndex_cancel {e : ℕ} (he : 0 < e) (d : ℤ) (i : Fin e) :
    translatedIndex he (-d) (translatedIndex he d i) = i := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [translatedIndex_coe, translatedIndex_coe, Int.emod_add_emod, add_assoc,
    add_neg_cancel, add_zero, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast i.isLt)]

/-- Translate a cyclically indexed family by an integer shift. -/
private def translatedIndexEquiv {e : ℕ} (he : 0 < e) (d : ℤ) : Fin e ≃ Fin e where
  toFun := translatedIndex he d
  invFun := translatedIndex he (-d)
  left_inv := translatedIndex_cancel he d
  right_inv i := by simpa only [neg_neg] using translatedIndex_cancel he (-d) i

section Additive

variable {O K O' K' V : Type*} [CommRing O] [Field K] [Algebra O K] [CommRing O']
  [Field K'] [Algebra O' K'] [AddCommGroup V] [Module K V] [Module O V]
  [IsScalarTower O K V] [Module K' V] [Module O' V] [IsScalarTower O' K' V]
  {C : LatticeChain O K V} {D : LatticeChain O' K' V} {i j : ℤ}

private def layerAddHom (f : V ≃+ V)
    (hi : ∀ v, f v ∈ D.lattice j ↔ v ∈ C.lattice i)
    (hj : ∀ v, f v ∈ D.lattice (j + 1) ↔ v ∈ C.lattice (i + 1)) : C.Layer i →+ D.Layer j where
  toFun q := Quotient.liftOn' q (fun v => D.intervalMk j (j + 1) (f v.1) ((hi _).mpr v.2)) (by
    intro a b hab
    rw [D.intervalMk_eq_iff, ← map_sub, hj]
    exact (Submodule.quotientRel_def (C.intervalSubmodule i (i + 1))).mp hab)
  map_zero' := by
    change D.intervalMk j (j + 1) (f 0) _ = 0
    rw [D.intervalMk_eq_zero_iff, map_zero]
    exact zero_mem _
  map_add' := by
    intro q r
    induction q using Submodule.Quotient.induction_on with
    | H a =>
      induction r using Submodule.Quotient.induction_on with
      | H b =>
        change D.intervalMk j (j + 1) (f ((a : V) + b)) _ =
          Submodule.Quotient.mk (⟨f (a : V), (hi _).mpr a.2⟩ +
            ⟨f (b : V), (hi _).mpr b.2⟩ : D.lattice j)
        exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add f (a : V) b))

/-- An additive automorphism identifying two successive pairs of lattices induces an
additive equivalence of the quotients, even when the scalar rings differ. -/
private def layerAddEquiv (f : V ≃+ V)
    (hi : ∀ v, f v ∈ D.lattice j ↔ v ∈ C.lattice i)
    (hj : ∀ v, f v ∈ D.lattice (j + 1) ↔ v ∈ C.lattice (i + 1)) : C.Layer i ≃+ D.Layer j where
  toFun := layerAddHom f hi hj
  invFun := layerAddHom f.symm
    (fun v => by rw [← hi, f.apply_symm_apply]) (fun v => by rw [← hj, f.apply_symm_apply])
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (f.symm_apply_apply (v : V)))
  right_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (f.apply_symm_apply (v : V)))
  map_add' := map_add (layerAddHom f hi hj)

private theorem layerAddEquiv_mk (f : V ≃+ V)
    (hi : ∀ v, f v ∈ D.lattice j ↔ v ∈ C.lattice i)
    (hj : ∀ v, f v ∈ D.lattice (j + 1) ↔ v ∈ C.lattice (i + 1)) (v : V) (hv : v ∈ C.lattice i) :
    layerAddEquiv f hi hj (C.intervalMk i (i + 1) v hv) =
      D.intervalMk j (j + 1) (f v) ((hi _).mpr hv) :=
  rfl

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [IsLocalRing O']

/-- Once residue scalars agree on successive quotients, relative layers with lattice
sets differing by an index translation are semilinearly equivalent after cyclic
reindexing. On each pair of layers the comparison is induced by a source field unit. -/
theorem exists_layerEquivs_of_residueComparison
    (d : ℤ) (hd : ∀ i v, v ∈ D.lattice i ↔ v ∈ C.lattice (i + d)) {e : ℕ}
    (he : e = C.period) (γ : ResidueField O ≃+* ResidueField O')
    (hγ : ∀ (b : O) (b' : O'), residue _ b' = γ (residue _ b) →
      ∀ i v, v ∈ C.lattice i → b • v - b' • v ∈ C.lattice (i + 1)) :
    ∃ s : Fin e ≃ Fin e, ∃ a : Fin e → Kˣ,
    ∃ hmem : ∀ (i : Fin e) (v : V),
      (a i : K) • v ∈ D.lattice ((i : ℕ) : ℤ) ↔ v ∈ C.lattice ((s i : ℕ) : ℤ),
    ∃ τ : ∀ i : Fin e, C.Layer ((s i : ℕ) : ℤ) ≃+ D.Layer ((i : ℕ) : ℤ),
    (∀ i (c : ResidueField O) (x : C.Layer ((s i : ℕ) : ℤ)), τ i (c • x) = γ c • τ i x) ∧
    ∀ i v (hv : v ∈ C.lattice ((s i : ℕ) : ℤ)),
      τ i (C.intervalMk _ _ v hv) = D.intervalMk _ _ ((a i : K) • v) ((hmem i v).mpr hv) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hepos : 0 < e := he ▸ C.period_pos
  let s := translatedIndexEquiv hepos d
  let t (i : Fin e) := (((i : ℕ) : ℤ) + d) / (e : ℤ)
  let a₀ := Units.mk0 (algebraMap O K π)
    ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hπ.ne_zero)
  let a (i : Fin e) := a₀ ^ t i
  let g (i : Fin e) := C.uniformizerStabilizer hπ ^ t i
  have hg (i : Fin e) (v : V) : ((g i).val : Module.End K V) v = (a i : K) • v := by
    change (↑(Units.map (algebraMap K (Module.End K V)).toMonoidHom a₀ ^ t i) : Module.End K V) v = _
    rw [← map_zpow]
    rfl
  have hshift (i : Fin e) : C.stabilizerValuation (g i) = t i * e := by
    rw [show g i = C.uniformizerStabilizer hπ ^ t i from rfl, C.stabilizerValuation_zpow,
      C.uniformizerStabilizer_shift, ← he]
  have hj (i : Fin e) : ((i : ℕ) : ℤ) + d = ((s i : ℕ) : ℤ) + t i * e := by
    change _ = ((translatedIndex hepos d i : ℕ) : ℤ) + _
    rw [translatedIndex_coe]
    exact (Int.emod_add_ediv_mul _ _).symm
  have hmem (i : Fin e) (v : V) :
      (a i : K) • v ∈ D.lattice ((i : ℕ) : ℤ) ↔ v ∈ C.lattice ((s i : ℕ) : ℤ) := by
    rw [hd, hj, ← hshift, ← hg]
    exact C.mem_lattice_stabilizer_iff (g i) ((s i : ℕ) : ℤ) v
  have hmem' (i : Fin e) (v : V) :
      (a i : K) • v ∈ D.lattice (((i : ℕ) : ℤ) + 1) ↔
        v ∈ C.lattice (((s i : ℕ) : ℤ) + 1) := by
    rw [hd, add_right_comm ((i : ℕ) : ℤ) 1 d, hj, add_right_comm ((s i : ℕ) : ℤ) (t i * e) 1,
      ← hshift, ← hg]
    exact C.mem_lattice_stabilizer_iff (g i) (((s i : ℕ) : ℤ) + 1) v
  let f (i : Fin e) : V ≃+ V := (LinearMap.GeneralLinearGroup.toLinearEquiv (g i).val).toAddEquiv
  have hf (i : Fin e) (v : V) : f i v = (a i : K) • v := hg i v
  have hf₀ (i : Fin e) (v : V) :
      f i v ∈ D.lattice ((i : ℕ) : ℤ) ↔ v ∈ C.lattice ((s i : ℕ) : ℤ) := by
    rw [hf]
    exact hmem i v
  have hf₁ (i : Fin e) (v : V) :
      f i v ∈ D.lattice (((i : ℕ) : ℤ) + 1) ↔ v ∈ C.lattice (((s i : ℕ) : ℤ) + 1) := by
    rw [hf]
    exact hmem' i v
  let τ (i : Fin e) : C.Layer ((s i : ℕ) : ℤ) ≃+ D.Layer ((i : ℕ) : ℤ) :=
    layerAddEquiv (f i) (hf₀ i) (hf₁ i)
  have hmk (i : Fin e) (v : V) (hv : v ∈ C.lattice ((s i : ℕ) : ℤ)) :
      τ i (C.intervalMk _ _ v hv) = D.intervalMk _ _ ((a i : K) • v) ((hmem i v).mpr hv) := by
    rw [show τ i = layerAddEquiv (f i) (hf₀ i) (hf₁ i) from rfl, layerAddEquiv_mk]
    exact D.intervalMk_congr (hf i v) _ _
  refine ⟨s, a, hmem, τ, ?_, hmk⟩
  intro i c x
  obtain ⟨b, rfl⟩ := residue_surjective c
  obtain ⟨b', hb'⟩ := residue_surjective (γ (residue _ b))
  obtain ⟨v, hv, rfl⟩ := C.intervalMk_surjective ((s i : ℕ) : ℤ) (((s i : ℕ) : ℤ) + 1) x
  rw [← hb', ← ResidueField.algebraMap_eq, ← ResidueField.algebraMap_eq,
    IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
  change τ i (C.intervalMk _ _ (b • v) ((C.lattice _).smul_mem b hv)) =
    b' • τ i (C.intervalMk _ _ v hv)
  rw [hmk, hmk]
  change D.intervalMk _ _ ((a i : K) • (b • v)) _ =
    D.intervalMk _ _ (b' • ((a i : K) • v)) ((D.lattice _).smul_mem b' ((hmem i v).mpr hv))
  rw [D.intervalMk_eq_iff, ← algebraMap_smul K b v, smul_comm (a i : K) (algebraMap O K b),
    algebraMap_smul, hd, add_right_comm ((i : ℕ) : ℤ) (1 : ℤ) d]
  exact hγ b b' hb' _ _ ((hd _ _).mp ((hmem i v).mpr hv))

end Additive

end Langlands.BushnellKutzko
