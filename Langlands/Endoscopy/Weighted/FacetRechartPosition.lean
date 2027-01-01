import Langlands.Endoscopy.Weighted.FacetRechartDescent
import Langlands.Endoscopy.Weighted.FacetSubgroupCarryReduction
import Langlands.Endoscopy.Weighted.FacetTameRepresentativeProof

/-! # A common admissible source for a change of chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.LeadingMotion

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open PositionDescent
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R S U : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart S P} {h : S ⊆ R} {i : M.G ⟶ C.G}
  {t : Transport R k} {q q' : Transport S k} {v w : ToralPoint D ℚ} {d : ℚ} {N : ℕ}
  {W : Words U}

local notation "K" => SeparableClosure F

private theorem tame_height {g : GeometricLie.Points K M.G}
    (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) (p : rationalPoints M.G) :
    ∃ H : rationalCharacters M.G →+ ℚ, (∀ χ, ¬ ringChar k ∣ (H χ).den) ∧
      ∀ χ : rationalCharacters M.G, LocalField.algebraicExtensionAddValuation F K
        (Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F K) (g ≫ χ.toMul.hom.hom)).val +
          (valuationHeight M.G p χ : WithTop ℝ) = ((H χ : ℚ) : ℝ) := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  have hval : ∀ χ : rationalCharacters M.G, ∃ q : ℚ, ¬ ringChar k ∣ q.den ∧
      LocalField.algebraicExtensionAddValuation F K
        (Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F K) (g ≫ χ.toMul.hom.hom)).val =
          ((q : ℝ) : WithTop ℝ) := by
    intro χ
    have hmem : ((Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F K)
        (g ≫ χ.toMul.hom.hom)).val : K) ∈ B.tameField := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup B.tameField]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ =>
        character_fixed M.G g χ σ (hg σ hσ)
    exact val_tame hmem (Units.ne_zero _)
  choose qg hden hqg using hval
  have hadd : ∀ χ ψ, qg (χ + ψ) = qg χ + qg ψ := by
    intro χ ψ
    have e := hqg (χ + ψ)
    rw [rationalCharacters.comp_add g χ ψ, map_mul, Units.val_mul, AddValuation.map_mul,
      hqg χ, hqg ψ, ← WithTop.coe_add, WithTop.coe_eq_coe, ← Rat.cast_add] at e
    exact (Rat.cast_injective e).symm
  let Q : rationalCharacters M.G →+ ℚ := AddMonoidHom.mk' qg hadd
  let J : rationalCharacters M.G →+ ℚ :=
    (Int.castAddHom ℚ).comp (rationalCharacterValuation M.G p).toAdd
  refine ⟨Q - J, fun χ => primeDen_sub hp (hden χ) ?_, fun χ => ?_⟩
  · change ¬ ringChar k ∣ (((rationalCharacterValuation M.G p).toAdd χ : ℤ) : ℚ).den
    rw [Rat.den_intCast]
    exact hp.not_dvd_one
  · have hJ : valuationHeight M.G p χ = -((J χ : ℚ) : ℝ) := by simp [J, valuationHeight]
    rw [hqg χ, hJ, ← WithTop.coe_add, WithTop.coe_eq_coe, AddMonoidHom.sub_apply, Rat.cast_sub]
    exact (sub_eq_add_neg _ _).symm

private theorem smul_adjoint_eq (p : rationalPoints M.G) (σ : Gal(K/F))
    (Y : Additive (lieKernel M.G K)) :
    σ • M.geometricAdjoint p Y = M.geometricAdjoint p (σ • Y) := by
  simp only [Chart.geometricAdjoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [smul_adjoint, smul_rational]

/-- Correct the central height of the source and choose a tame representative.
The changed chart is only required to realize its transport. -/
theorem admissible_source (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hn : M.NormalizedBy W) (ht : M.Realizes q) (hM : M.MaxApartment)
    {g : GeometricLie.Points K M.G} (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g)
    (ht' : (M.rechart g).Realizes q') (hw : q'.Admissible w d) :
    ∃ z, q.Admissible z d ∧ ∃ p, M.CarriesTo g z w p := by
  obtain ⟨z, p, hb⟩ := rechart_bounds hp hr hn ht hM ht' hw.1
  obtain ⟨H, hden, hH⟩ := tame_height (M := M) hg p
  let δ := (w - z).toAddMonoidHom.comp (LeviHeight.restrict M.p M.L) - H
  obtain ⟨c, hc, -, hδ⟩ :=
    restrictedHeightStatement q ht (Set.Subset.refl S) (𝟙 M.G) (Chart.Restricts.refl M) δ
  have hχ (χ) : (z + c) (LeviHeight.restrict M.p M.L χ) =
      w (LeviHeight.restrict M.p M.L χ) - H χ := by
    rw [LinearMap.add_apply, hδ]
    change z _ + ((w - z) _ - H χ) = _
    rw [LinearMap.sub_apply]
    ring
  have hrz : ∀ a : S, ¬ ringChar k ∣ ((z + c) (D.datum.root a)).den := by
    intro a
    rw [LinearMap.add_apply, hc, add_zero]
    refine tame_of_fixed_bound ht' hw.2.1 (Z := M.geometricAdjoint p (M.root a)) ?_ fun r =>
      (M.splitBound_root_iff z r a).symm.trans (hb r _).symm
    intro σ hσ
    have hσ' : ∀ x : B.tameField, σ x.val = x.val :=
      fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x.val x.property
    rw [smul_adjoint_eq, ht.tame σ hσ' a]
  have hcz : ∀ χ : rationalCharacters M.G,
      ¬ ringChar k ∣ ((z + c) (LeviHeight.restrict M.p M.L χ)).den := by
    intro χ
    rw [hχ]
    exact primeDen_sub (CharP.char_is_prime k (ringChar k)) (hw.2.1 _) (hden χ)
  obtain ⟨u, hu, hur, huc⟩ := facetTameRepresentative hp hr M (z + c) hrz hcz
  have hbu : ∀ r Y, (M.rechart g).splitBound w r (M.geometricAdjoint p Y) ↔
      M.splitBound u r Y := fun r Y => (hb r Y).trans
        (((M.splitBound_eq_iff.mpr hur) r Y).trans
          (SubsystemMotion.splitBound_add_iff M hc r Y)).symm
  refine ⟨u, ⟨ht.position_iff.mpr fun σ r Y => ?_, hu, hw.2.2⟩, p, ⟨fun χ => ?_, hbu⟩⟩
  · rw [← hbu, ← hbu, ← smul_adjoint_eq]
    exact ht'.position_iff.mp hw.1 σ r _
  · rw [hH, LinearMap.sub_apply, huc, hχ, sub_sub_cancel]

/-- Lift the admissible source in the subsystem to a position of the original
ambient transport, preserving the change of chart and the rational element. -/
theorem ambient_source (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (hi : C.Restricts M h i) (hW : M.NormalizedBy W)
    (hq : t.Restricts q h) (hM : M.Realizes q) (hmax : M.MaxApartment)
    {g : GeometricLie.Points K M.G} (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g)
    (hM' : (M.rechart g).Realizes q') (hv : t.Admissible v d) (hw : q'.Admissible w d) :
    ∃ z, t.Admissible z d ∧ ∃ p, M.CarriesTo g z w p := by
  obtain ⟨z, hz, p, hb⟩ := admissible_source hp hr hW hM hmax hg hM' hw
  obtain ⟨z', hz', ha, hχ⟩ := liftPosition hp hr ht hq hv hz
  refine ⟨z', hz', p, ⟨fun χ => ?_, fun r X => ?_⟩⟩
  · rw [LinearMap.sub_apply, hχ _ (Chart.Restricts.weight_restrict ht hi χ),
      ← LinearMap.sub_apply]
    exact hb.height χ
  · exact (hb.bounds r X).trans ((M.splitBound_eq_iff.mpr ha) r X).symm

end Langlands.Endoscopy.Weighted.Facet.LeadingMotion
