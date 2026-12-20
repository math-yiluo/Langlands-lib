import Langlands.Endoscopy.Tempered.EvenLeviTopologyStatement
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Proof of the continuous Levi coordinates for quasi-split `SO_{2m+2}` -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open EvenOrthogonal EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

namespace EvenLeviTopology

attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_sigmaCompactSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

section Entries

variable {m : ℕ} {d : F.Carrierˣ}

/-- A group isomorphism onto a subgroup of the matrix model is continuous as soon as the matrix
entries of its values are continuous. -/
theorem continuous_of_entries {X : Type*} [TopologicalSpace X] [Group X] [IsTopologicalGroup X]
    {H : Subgroup (points m d)} (e : X ≃* H)
    (h : ∀ i j : Index m, Continuous fun x => (e x).val.val.val (coord m i) (coord m j)) :
    Continuous e := by
  have hval : ∀ y z : Coord m, Continuous fun x => (e x).val.val.val y z := by
    intro y z
    obtain ⟨i, rfl⟩ := (Comparison.coordEquiv m).surjective y
    obtain ⟨j, rfl⟩ := (Comparison.coordEquiv m).surjective z
    exact h i j
  have hmat : Continuous fun x => ((e x).val.val : Matrix (Coord m) (Coord m) F.Carrier) :=
    continuous_pi fun y => continuous_pi fun z => hval y z
  have hinv : Continuous fun x =>
      ((((e x).val.val)⁻¹ : GeneralLinear _ F.Carrier) : Matrix (Coord m) (Coord m) F.Carrier) := by
    have heq : (fun x =>
        ((((e x).val.val)⁻¹ : GeneralLinear _ F.Carrier) : Matrix (Coord m) (Coord m) F.Carrier)) =
        (fun x => ((e x).val.val : Matrix (Coord m) (Coord m) F.Carrier)) ∘ fun x => x⁻¹ := by
      funext x
      simp [map_inv]
    rw [heq]
    exact hmat.comp continuous_inv
  have hGL : Continuous fun x => ((e x).val.val : GeneralLinear _ F.Carrier) :=
    Units.continuous_iff.mpr ⟨hmat, hinv⟩
  exact (hGL.subtype_mk _).subtype_mk _

/-- The entries of the paired action depend continuously on the blocks. -/
theorem continuous_pairedAction {n : ℕ} (c : Cuts n) (u v : ℕ → Space m F.Carrier)
    (x : Space m F.Carrier) (i : Index m) :
    Continuous fun a : c.Blocks F.Carrier => c.pairedAction d u v a x i := by
  simp only [Cuts.pairedAction, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun l _ => ?_
  have h1 : Continuous fun a : c.Blocks F.Carrier => (a b).val k l :=
    (Units.continuous_val.comp (continuous_apply b)).matrix_elem k l
  have h2 : Continuous fun a : c.Blocks F.Carrier => ((a b)⁻¹).val l k :=
    (Units.continuous_coe_inv.comp (continuous_apply b)).matrix_elem l k
  exact ((h1.mul continuous_const).mul continuous_const).add
    ((h2.mul continuous_const).mul continuous_const)

/-- The rational model of a point of the matrix model acts by the entries of the point. -/
theorem specialEquiv_symm_apply (g : points m d) (w : Space m F.Carrier) (i : Index m) :
    ((Comparison.specialEquiv m d).symm g).val.val w i =
      ∑ k, g.val.val (coord m i) (coord m k) * w k := by
  have h1 : ∀ k, g.val.val (coord m i) (coord m k) =
      matrix ((Comparison.specialEquiv m d).symm g).val i k := by
    intro k
    rw [← Comparison.rep_apply, ← Comparison.specialEquiv_apply, MulEquiv.apply_symm_apply]
  have h2 : ((Comparison.specialEquiv m d).symm g).val.val w =
      Matrix.mulVec (matrix ((Comparison.specialEquiv m d).symm g).val) w := by
    rw [matrix, LinearMap.toMatrix'_mulVec]
    rfl
  simp_rw [h1, h2]
  simp [Matrix.mulVec, dotProduct]

/-- The entries of the action of the rational model depend continuously on the matrix. -/
theorem continuous_specialEquiv_symm_apply (w : Space m F.Carrier) (i : Index m) :
    Continuous fun g : points m d => ((Comparison.specialEquiv m d).symm g).val.val w i := by
  simp_rw [specialEquiv_symm_apply]
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _).mul continuous_const

end Entries

section Levi

variable {m : ℕ} {d : F.Carrierˣ}

/-- The Levi subgroup of a label shape is closed in `GL_N(F)`: it is cut out by the vanishing
of the entries between coordinates of different labels. -/
theorem isClosed_leviSubgroup {N : ℕ} {lab : Fin N → ℤ} (hlab : Monotone lab) :
    IsClosed ((SelfDualBlocks.shape lab).leviSubgroup F.Carrier :
      Set (GeneralLinear N F.Carrier)) := by
  have heq : ((SelfDualBlocks.shape lab).leviSubgroup F.Carrier :
      Set (GeneralLinear N F.Carrier)) = ⋂ x, ⋂ y, ⋂ (_ : lab x ≠ lab y),
        {g : GeneralLinear N F.Carrier | (g : Matrix (Fin N) (Fin N) F.Carrier) x y = 0} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact SelfDualBlocks.mem_leviSubgroup_iff F.Carrier hlab g
  rw [heq]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem x y) continuous_const

/-- The Levi subgroup of a standard parabolic is closed in the matrix model. -/
theorem isClosed_levi (s : StandardFlag m d) :
    IsClosed ((standardParabolic F s).M : Set (points m d)) :=
  (Aubert.General.isClosed_conjugateSubgroup (basis s)
    (isClosed_leviSubgroup F (SplitBC.cutLabel_monotone _))).preimage continuous_subtype_val

/-- The Levi subgroup of a standard parabolic is locally compact. -/
theorem locallyCompactSpace_levi (s : StandardFlag m d) :
    LocallyCompactSpace (standardParabolic F s).M :=
  (isClosed_levi F s).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- A continuous group isomorphism from a σ-compact topological group onto the Levi subgroup of
a standard parabolic is open by the open mapping theorem, hence an isomorphism of topological
groups. -/
def toContinuousMulEquiv {X : Type*} [TopologicalSpace X] [Group X] [IsTopologicalGroup X]
    [SigmaCompactSpace X] (s : StandardFlag m d) (e : X ≃* (standardParabolic F s).M)
    (he : Continuous e) : X ≃ₜ* (standardParabolic F s).M :=
  haveI := locallyCompactSpace_levi F s
  haveI : BaireSpace (standardParabolic F s).M := BaireSpace.of_t2Space_locallyCompactSpace
  { e with
    continuous_toFun := he
    continuous_invFun := e.toEquiv.continuous_symm_iff.mpr
      (MonoidHom.isOpenMap_of_sigmaCompact e.toMonoidHom e.surjective he) }

theorem toContinuousMulEquiv_apply {X : Type*} [TopologicalSpace X] [Group X]
    [IsTopologicalGroup X] [SigmaCompactSpace X] (s : StandardFlag m d)
    (e : X ≃* (standardParabolic F s).M) (he : Continuous e) (x : X) :
    toContinuousMulEquiv F s e he x = e x := rfl

end Levi

variable (m : ℕ) (d : F.Carrierˣ)

/-- The block chart: the Levi product of `blockLeviProductStatement`, with the residual factor
written in matrix coordinates, is continuous with continuous inverse. -/
theorem exists_blockChart (s : StandardFlag m d) (hs : s.wing = none ∨ s.cuts.last = m) :
    ∃ e, IsEvenBlockChart F s e := by
  obtain ⟨e₀, he₀⟩ := MatrixModel.blockLeviProductStatement F m d s hs
  let e₁ : (s.cuts.Blocks F.Carrier × points (m - s.cuts.last) d) ≃*
      (standardParabolic F s).M :=
    (MulEquiv.prodCongr (MulEquiv.refl _) (Comparison.specialEquiv _ d).symm).trans e₀
  have hentry : ∀ x i j, (e₁ x).val.val.val (coord m i) (coord m j) =
      s.cuts.blockAction x.1 ((Comparison.specialEquiv _ d).symm x.2).val (Pi.single j 1) i :=
    fun x i j => he₀ _ _ i j
  have hc : Continuous e₁ := by
    refine continuous_of_entries F e₁ fun i j => ?_
    simp_rw [hentry]
    simp only [Cuts.blockAction, Pi.add_apply, Finset.sum_apply]
    refine ((continuous_pairedAction F _ _ _ _ i).comp continuous_fst).add
      (continuous_finsetSum _ fun k _ => ?_)
    simp only [Pi.single_apply]
    exact continuous_if_const _
      (fun _ => (continuous_specialEquiv_symm_apply F _ k).comp continuous_snd)
      (fun _ => continuous_const)
  have : SigmaCompactSpace (points (m - s.cuts.last) d) :=
    (isClosed_points F _ d).sigmaCompactSpace
  refine ⟨toContinuousMulEquiv F s e₁ hc, fun a h i j => ?_⟩
  rw [toContinuousMulEquiv_apply]
  change (e₀ (a, (Comparison.specialEquiv _ d).symm (Comparison.specialEquiv _ d h))).val.val.val
    (coord m i) (coord m j) = _
  rw [MulEquiv.symm_apply_apply]
  exact he₀ a h i j

/-- The wing chart: the Levi product of `wingLeviProductStatement` is continuous with
continuous inverse. -/
theorem exists_wingChart (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val}) :
    ∃ e, IsEvenWingChart F (d := d) c r e := by
  obtain ⟨e₀, he₀⟩ := MatrixModel.wingLeviProductStatement F m d c r
  have hc : Continuous e₀ := by
    refine continuous_of_entries F e₀ fun i j => ?_
    simp_rw [he₀]
    simp only [Cuts.wingAction]
    exact continuous_pairedAction F _ _ _ _ i
  exact ⟨toContinuousMulEquiv F _ e₀ hc, fun a i j => he₀ a i j⟩

end EvenLeviTopology

/-- Continuous Levi coordinates in both descriptions of the connected group. -/
theorem evenLeviTopologyStatement : EvenLeviTopologyStatement.{u} := by
  intro p _ F m d
  exact ⟨fun s hs => EvenLeviTopology.exists_blockChart F m d s hs,
    fun c r => EvenLeviTopology.exists_wingChart F m d c r⟩

end Langlands.Endoscopy.Tempered
