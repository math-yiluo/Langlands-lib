import Langlands.BushnellKutzko.SplitTypeJacquet.ReorderedCentralizer
import Langlands.BushnellKutzko.SplitTypeJacquet.CentralizerCoordinates
import Langlands.BushnellKutzko.SplitTypeJacquet.FiniteReorder

/-! # Cuspidal data on a reordered relative lattice chain -/

noncomputable section

set_option maxHeartbeats 600000

open ValuativeRel Langlands.FiniteGeneralLinear Langlands.GeneralLinear

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (φ : subfieldIntegers F E ≃+* 𝒪[E])
  (hφ : ∀ x, algebraMap 𝒪[E] E (φ x) = algebraMap _ E x)
  (L : LatticeChain 𝒪[F] F V) (hL : ∀ t : Eˣ, subfieldUnits F E V t ∈ L.stabilizer)

local notation "L_E" => (LatticeChain.subfieldChain L E hL)
local notation "C" => (centralizerChain φ hφ L hL)

private def layerSemilinearEquiv (i : ℤ) :
    haveI := RingHomInvPair.of_ringEquiv (residueEquivE φ)
    haveI := RingHomInvPair.of_ringEquiv_symm (residueEquivE φ)
    (L_E).Layer i ≃ₛₗ[RingHomClass.toRingHom (residueEquivE φ)] (C).Layer i := by
  letI := RingHomInvPair.of_ringEquiv (residueEquivE φ)
  letI := RingHomInvPair.of_ringEquiv_symm (residueEquivE φ)
  exact { __ := layerEquivE φ hφ L hL i, map_smul' := layerEquivE_smul φ hφ L hL i }

/-- Pull a layer basis back from the valuation ring to the integral closure. -/
def untransportBasis {ι : Type*} (i : ℤ)
    (b : Module.Basis ι 𝓀[E] ((C).Layer i)) :
    Module.Basis ι (IsLocalRing.ResidueField (subfieldIntegers F E)) ((L_E).Layer i) := by
  letI := RingHomInvPair.of_ringEquiv (residueEquivE φ)
  letI := RingHomInvPair.of_ringEquiv_symm (residueEquivE φ)
  exact Module.Basis.ofRepr (((layerSemilinearEquiv φ hφ L hL i).trans b.repr).trans
    (Finsupp.mapRange.linearEquiv (residueEquivE φ).toSemilinearEquiv).symm)

variable (a : (LatticeChain.subfieldChain L E hL).CuspidalLayerData)
  {ϖ : 𝒪[E]} (hϖ : Irreducible ϖ)
  (σ : Equiv.Perm (Fin (centralizerChain φ hφ L hL).period))

local notation "aE" => (transportLayerData φ hφ L hL a)

/-- Reorder the jumps of the centralizer chain in the adapted basis of the layer datum. -/
def reorderedTypeChain : LatticeChain 𝒪[F] F V := by
  let data : (C).CuspidalLayerData := transportLayerData φ hφ L hL a
  exact reorderedLift φ hφ L hL (d := data.rank) data.basis hϖ σ

local notation "L'" => (reorderedTypeChain φ hφ L hL a hϖ σ)

theorem reorderedTypeChain_normalized (t : Eˣ) :
    subfieldUnits F E V t ∈ LatticeChain.stabilizer (L') :=
  reorderedLift_normalized φ hφ L hL (d := (aE).rank) (aE).basis hϖ σ t

local notation "hL'" => (reorderedTypeChain_normalized φ hφ L hL a hϖ σ)
local notation "L'_E" => (LatticeChain.subfieldChain L' E hL')
local notation "C'" => (centralizerChain φ hφ L' hL')

theorem centralizerChain_reorderedTypeChain :
    C' = reorderedChain C (d := (aE).rank) (aE).basis hϖ σ :=
  centralizerChain_reorderedLift φ hφ L hL (d := (aE).rank) (aE).basis hϖ σ

theorem reorderedCentralizer_period : (C').period = (C).period :=
  (congrArg LatticeChain.period (centralizerChain_reorderedTypeChain φ hφ L hL a hϖ σ)).trans
    (reorderedChain_period C (d := (aE).rank) (aE).basis hϖ σ)

theorem reorderedSubfield_period : (L'_E).period = (C).period :=
  (centralizerChain_period φ hφ L' hL').symm.trans (reorderedCentralizer_period φ hφ L hL a hϖ σ)

/-- The old layer supplying the cuspidal factor on a given reordered layer. -/
def reorderedLayerIndex : Fin (L'_E).period ≃ Fin (L_E).period :=
  (finCongr (reorderedSubfield_period φ hφ L hL a hϖ σ)).trans
    (σ.trans (finCongr (centralizerChain_period φ hφ L hL)))

/-- Install the permuted factors in the residue bases of the reordered relative chain. -/
def reorderedLayerData : (L'_E).CuspidalLayerData where
  rank i := a.rank (reorderedLayerIndex φ hφ L hL a hϖ σ i)
  dim i := a.dim (reorderedLayerIndex φ hφ L hL a hϖ σ i)
  basis i := untransportBasis φ hφ L' hL' ((i : ℕ) : ℤ) (by
    rw [centralizerChain_reorderedTypeChain]
    exact reorderedLayerBasis C (d := (aE).rank) (aE).basis hϖ σ
      (Fin.cast (reorderedSubfield_period φ hφ L hL a hϖ σ) i))
  factor i := a.factor (reorderedLayerIndex φ hφ L hL a hϖ σ i)
  cuspidal i := a.cuspidal (reorderedLayerIndex φ hφ L hL a hϖ σ i)

theorem reorderedLayerData_factorClass (i : Fin (L'_E).period) :
    (reorderedLayerData φ hφ L hL a hϖ σ).factorClass i =
      a.factorClass (reorderedLayerIndex φ hφ L hL a hϖ σ i) :=
  rfl

variable {m : ℕ} (hV : Module.finrank E V = m + 1)

local notation "a'E" => (transportLayerData φ hφ L' hL' (reorderedLayerData φ hφ L hL a hϖ σ))

/-- The induced reindexing in the finite parabolic, where layers are listed in reverse order. -/
def reorderedBlockIndex : Fin (C').period ≃ Fin (C).period :=
  Fin.revPerm.trans ((finCongr (centralizerChain_period φ hφ L' hL')).trans
    ((finCongr (reorderedSubfield_period φ hφ L hL a hϖ σ)).trans (σ.trans Fin.revPerm)))

private def layerLabel {D : LatticeChain 𝒪[E] E V} (b : D.CuspidalLayerData)
    (i : Fin D.period) : PositiveCuspidalLabel 𝓀[E] :=
  ⟨⟨b.rank i, layerRank_posV b i⟩,
    CuspidalModelClass.ofRepresentation (b.factor i) (b.cuspidal i).1 (b.cuspidal i).2⟩

theorem reorderedLayerData_blockLabel (i : Fin (C').period) :
    (layerDatumV hV (a'E)).blockLabel i =
      (layerDatumV hV aE).blockLabel (reorderedBlockIndex φ hφ L hL a hϖ σ i) := by
  have hi : Fin.revPerm (reorderedBlockIndex φ hφ L hL a hϖ σ i) =
      σ (Fin.cast (reorderedSubfield_period φ hφ L hL a hϖ σ)
        (Fin.cast (centralizerChain_period φ hφ L' hL') (Fin.revPerm i))) := by
    simp [reorderedBlockIndex]
  change layerLabel (a'E) (Fin.revPerm i) =
    layerLabel aE (Fin.revPerm (reorderedBlockIndex φ hφ L hL a hϖ σ i))
  rw [hi]
  rfl

theorem reorderedLayerData_labels :
    (layerDatumV hV (a'E)).labels = (layerDatumV hV aE).labels := by
  let e := reorderedBlockIndex φ hφ L hL a hϖ σ
  let l : Fin (C).period → PositiveCuspidalLabel 𝓀[E] := (layerDatumV hV aE).blockLabel
  calc
    _ = Finset.univ.val.map (l ∘ e) :=
      congrArg (fun f => Finset.univ.val.map f)
        (funext (reorderedLayerData_blockLabel φ hφ L hL a hϖ σ hV))
    _ = (Finset.univ.val.map e).map l := (Multiset.map_map l e _).symm
    _ = _ := congrArg (Multiset.map l) (congrArg Finset.val (Finset.map_univ_equiv e))

private theorem label_comp_eq_of_factorClass_eq
    {k k' : Type*} [Field k] [Field k'] [Finite k'] (ψ : k ≃+* k') {r r' d d' : ℕ}
    (hr : 0 < r) (hr' : 0 < r') (f : Representation ℂ (GeneralLinear r k) (Fin d → ℂ))
    (f' : Representation ℂ (GeneralLinear r' k) (Fin d' → ℂ))
    (hf : f.IsIrreducible ∧ IsCuspidal f) (hf' : f'.IsIrreducible ∧ IsCuspidal f')
    (hg : Representation.IsIrreducible (f.comp (glMap ψ.symm)) ∧
      IsCuspidal (f.comp (glMap ψ.symm)))
    (hg' : Representation.IsIrreducible (f'.comp (glMap ψ.symm)) ∧
      IsCuspidal (f'.comp (glMap ψ.symm)))
    (h : (⟨r, (CuspidalRep.of f hf.1 hf.2).isoClass⟩ : Σ n : ℕ, CuspidalClass n k) =
      ⟨r', (CuspidalRep.of f' hf'.1 hf'.2).isoClass⟩) :
    (⟨⟨r, hr⟩, CuspidalModelClass.ofRepresentation (f.comp (glMap ψ.symm)) hg.1 hg.2⟩ :
        PositiveCuspidalLabel k') =
      ⟨⟨r', hr'⟩, CuspidalModelClass.ofRepresentation (f'.comp (glMap ψ.symm)) hg'.1 hg'.2⟩ := by
  have hv : r = r' := congrArg Sigma.fst h
  subst r'
  obtain ⟨e⟩ := (CuspidalRep.isoClass_eq_iff _ _).mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have he : Representation.Equiv (f.comp (glMap ψ.symm)) (f'.comp (glMap ψ.symm)) :=
    Representation.Equiv.mk e.toLinearEquiv (fun x => e.isIntertwining' (glMap ψ.symm x))
  exact congrArg (fun t : CuspidalModelClass r k' => (⟨⟨r, hr⟩, t⟩ : PositiveCuspidalLabel k'))
    ((CuspidalModelClass.ofRepresentation_eq_iff _ _ hg.1 hg'.1 hg.2 hg'.2).mpr ⟨he⟩)

omit [FiniteDimensional F E] in
private theorem transportLabel_eq_iff (i i' : Fin (C).period) :
    layerLabel aE i = layerLabel aE i' ↔
      a.factorClass (Fin.cast (centralizerChain_period φ hφ L hL) i) =
        a.factorClass (Fin.cast (centralizerChain_period φ hφ L hL) i') := by
  let u := Fin.cast (centralizerChain_period φ hφ L hL) i
  let v := Fin.cast (centralizerChain_period φ hφ L hL) i'
  exact ⟨factorClass_eq_of_label_comp_eq (residueEquivE φ) _ _ (a.factor u) (a.factor v)
    (a.cuspidal u) (a.cuspidal v) ((aE).cuspidal i) ((aE).cuspidal i'),
    label_comp_eq_of_factorClass_eq (residueEquivE φ) _ _ (a.factor u) (a.factor v)
      (a.cuspidal u) (a.cuspidal v) ((aE).cuspidal i) ((aE).cuspidal i')⟩

include hV in
/-- Inhomogeneous cuspidal layer factors can be reordered to separate their classes at
a cut with a nonempty set of layers on either side. -/
theorem exists_reorderedLayerData_separated (hne : ∃ i i', a.factorClass i ≠ a.factorClass i') :
    ∃ (σ : Equiv.Perm (Fin (C).period)) (j : ℕ),
      let L₁ := reorderedTypeChain φ hφ L hL a hϖ σ
      let h₁ := reorderedTypeChain_normalized φ hφ L hL a hϖ σ
      let C₁ := L₁.subfieldChain E h₁
      0 < j ∧ j < C₁.period ∧
      ∀ i i' : Fin C₁.period, (i : ℕ) < j → j ≤ (i' : ℕ) →
        (reorderedLayerData φ hφ L hL a hϖ σ).factorClass i ≠
          (reorderedLayerData φ hφ L hL a hϖ σ).factorClass i' := by
  let D := layerDatumV hV aE
  let e : Fin D.shape.length ≃ Fin (L_E).period :=
    Fin.revPerm.trans (finCongr (centralizerChain_period φ hφ L hL))
  obtain ⟨i, i', hi⟩ := hne
  obtain ⟨k, hk⟩ := e.surjective i
  obtain ⟨k', hk'⟩ := e.surjective i'
  have heq (s t : Fin D.shape.length) :
      D.blockLabel s = D.blockLabel t ↔ a.factorClass (e s) = a.factorClass (e t) :=
    transportLabel_eq_iff φ hφ L hL a (Fin.revPerm s) (Fin.revPerm t)
  obtain ⟨τ, j, hj₀, hj, hsep⟩ := exists_permute_separated D
    ⟨k, k', fun h => hi (hk ▸ hk' ▸ (heq k k').mp h)⟩
  let σ : Equiv.Perm (Fin (C).period) := Fin.revPerm.trans (τ.trans Fin.revPerm)
  let j' := (C).period - j
  have hp := reorderedSubfield_period φ hφ L hL a hϖ σ
  change j < (C).period at hj
  refine ⟨σ, j', ?_⟩
  dsimp only
  refine ⟨by dsimp only [j']; omega, by rw [hp]; dsimp only [j']; omega, ?_⟩
  intro s t hs ht h
  let r := Fin.revPerm (Fin.cast hp s)
  let r' := Fin.revPerm (Fin.cast hp t)
  have hr : j ≤ (r : ℕ) := by
    simp only [r, Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
    dsimp only [j'] at hs
    omega
  have hr' : (r' : ℕ) < j := by
    simp only [r', Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
    dsimp only [j'] at ht
    omega
  exact hsep r' r hr' hr ((heq (τ r') (τ r)).mpr h.symm)

end Langlands.BushnellKutzko.SplitTypeJacquet
