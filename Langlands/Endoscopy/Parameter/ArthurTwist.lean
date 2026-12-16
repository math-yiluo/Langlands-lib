import Langlands.Endoscopy.Parameter.TwistPairs
import Langlands.Endoscopy.Parameter.ParityComparisonStatement

/-! # Bounded twists of general linear Arthur parameters -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Langlands.FiniteRepresentation
universe u
variable {W : Type u} [Group W] {k : LocalKind} {n : ℕ}

private theorem continuous_scalarGL : Continuous (GeneralLinearGroup.scalar (Fin n) (R := ℂ)) := by
  have h : Continuous (Matrix.scalar (Fin n) (α := ℂ)) := by
    apply continuous_matrix
    intro i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.scalar_apply]
      exact continuous_id
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
  apply Units.continuous_iff.mpr
  exact ⟨h.comp Units.continuous_val, h.comp Units.continuous_coe_inv⟩

private theorem scalarGL_mul_val (z : ℂˣ) (g : ComplexGL n) :
    (GeneralLinearGroup.scalar _ z * g).val = (z : ℂ) • g.val := by
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

variable [TopologicalSpace W] (χ : W →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ)))

/-- Tensor by the scalar character pulled back along the Weil projection. -/
def twistA (A : ARep k W n) : ARep k W n := by
  let η := χ.toMonoidHom.comp ((weilProj k W).comp (MonoidHom.fst _ SL₂))
  have he (w : W) : aWeil (characterTwist A.val η) w =
      GeneralLinearGroup.scalar _ (χ w) * aWeil A.val w := by cases k <;> rfl
  refine ⟨characterTwist A.val η, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro w
    rw [he, scalarGL_mul_val, map_smul]
    exact Module.End.IsSemisimple_smul _ (A.property.1.1 w)
  · rw [funext he]
    exact (continuous_scalarGL.comp χ.continuous).mul A.property.1.2.1
  · intro i j
    obtain ⟨p,hp⟩ := A.property.1.2.2 i j
    refine ⟨p, fun d a => ?_⟩
    have hz : η (deligneIn k W d, a) = 1 := by
      change χ (weilProj k W (deligneIn k W d)) = 1
      cases k <;> exact map_one χ
    change (GeneralLinearGroup.scalar _ (η _) * A.val _).val i j = _
    rw [hz, map_one, one_mul, hp]
  · apply ((hc.image continuous_scalarGL).mul A.property.2).closure_of_subset
    rintro _ ⟨w,rfl⟩
    rw [he]
    exact ⟨_, ⟨χ w, subset_closure ⟨w, rfl⟩, rfl⟩, _, subset_closure ⟨w,rfl⟩, rfl⟩

/-- Character twist on simultaneous conjugacy classes. -/
def twistAClass : AClass k W n → AClass k W n :=
  Quotient.map (twistA χ hc) (by
    rintro A B ⟨g,hg⟩
    refine ⟨g, fun t => ?_⟩
    let z := χ (weilProj k W t.1)
    change g * (GeneralLinearGroup.scalar _ z * A.val t) =
      GeneralLinearGroup.scalar _ z * B.val t * g
    rw [← mul_assoc, ← GeneralLinearGroup.scalar_commute z, mul_assoc, hg t, mul_assoc])

theorem twistA_tempered (A : ARep k W n) : TemperedA (twistA χ hc A) ↔ TemperedA A := by
  have he (a : SL₂) : (twistA χ hc A).val (1,a) = A.val (1,a) := by
    change GeneralLinearGroup.scalar _ (χ (weilProj k W 1)) * A.val (1,a) = _
    rw [map_one, map_one, map_one, one_mul]
  simp only [TemperedA, he]

theorem twistAClass_swap (Y : AClass nonarchimedean W n) :
    twistAClass χ hc (swapClass Y) = swapClass (twistAClass χ hc Y) :=
  Quotient.inductionOn Y (fun _ => rfl)

variable [IsTopologicalGroup W] (ν : WeilNorm W) (A : ARep nonarchimedean W n)

theorem diagonalWeil_twistA : diagonalWeil (twistA χ hc A) ν =
    characterTwist (diagonalWeil A ν) χ.toMonoidHom := rfl

/-- The scalar matrix twist is the usual tensor by a character on the same vector space. -/
def twistAEquiv : FiniteRepresentation.Equiv (matrixObject (diagonalWeil (twistA χ hc A) ν))
    (FiniteRepresentation.twist χ.toMonoidHom (matrixObject (diagonalWeil A ν))) := by
  refine Representation.Equiv.mk (LinearEquiv.refl ℂ _) ?_
  intro w
  change LinearMap.id.comp (Matrix.toLin' (GeneralLinearGroup.scalar _ (χ w) *
    diagonalWeil A ν w).val) = ((χ w : ℂ) • Matrix.toLin' (diagonalWeil A ν w).val).comp LinearMap.id
  rw [scalarGL_mul_val, map_smul, LinearMap.id_comp, LinearMap.comp_id]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (ξ : weilSubgroup F E →ₜ* ℂˣ) (hb : IsCompact (closure (Set.range ξ)))

theorem infinitesimalClasses_twistAClass (Y : AClass nonarchimedean (weilSubgroup F E) n) :
    infinitesimalClasses (twistAClass ξ hb Y) =
      (infinitesimalClasses Y).map (twistBasisEquiv ξ) := by
  induction Y using Quotient.inductionOn with | h X
  change matrixConstituents (diagonalWeil (twistA ξ hb X) (artinNorm F E)) =
    (matrixConstituents (diagonalWeil X (artinNorm F E))).map (twistBasisEquiv ξ)
  rw [diagonalWeil_constituents, diagonalWeil_constituents]
  refine Eq.trans ?_ (weilConstituents_twist ξ ⟨_, diagonalWeil_continuous (artinNorm F E) X⟩)
  exact weilConstituents_equiv (twistAEquiv ξ hb _ X)

theorem QuadraticWeilLift.infinitesimalPairs_twistAClass (s : QuadraticWeilLift F E)
    (hξ : ∀ w, ξ (s.action w⁻¹) = ξ w) {t : ℕ} {d : Fin t → ℕ}
    (Y : ∀ i, AClass nonarchimedean (weilSubgroup F E) (d i)) :
    s.infinitesimalPairs (fun i => twistAClass ξ hb (Y i)) = s.infinitesimalPairs Y := by
  rw [infinitesimalPairs, infinitesimalPairs,
    ← s.pairCount_twist ξ hξ (∑ i, infinitesimalClasses (Y i))]
  congr 1
  change _ = Multiset.mapAddMonoidHom (twistBasisEquiv ξ) _
  simp only [map_sum, Multiset.mapAddMonoidHom_apply, infinitesimalClasses_twistAClass]

end Langlands.Endoscopy.Parameter
