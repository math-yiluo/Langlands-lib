import Langlands.Geometry.FormalGroup.DieudonneTangentStatement

/-! # Reduction of integral functionals on a Dieudonné module -/

noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (M : DieudonneModule p k)
local notation "W" => WittVector p k
local notation "ρ" => WittVector.constantCoeff (p := p) (R := k)
private local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩
set_option quotPrecheck false
set_option maxHeartbeats 600000
local notation "q" => (LinearMap.range M.F).mkQ

theorem quotient_smul (a : W) (x : M.FrobeniusQuotient) : (ρ) a • x = a • x := by
  let : Module (W ⧸ Ideal.span {(p : W)}) M.FrobeniusQuotient :=
    ((Module.isTorsionBy_quotient_iff (LinearMap.range M.F) (p : W)).mpr
      fun z => ⟨M.V z, M.FV z⟩).module
  let e := WittVector.quotientPEquiv (p := p) (k := k)
  change e.symm (e (Ideal.Quotient.mk _ a)) • x = _
  rw [e.symm_apply_apply]
  rfl

/-- Reduce a Witt functional which vanishes modulo `p` on Frobenius. -/
def cotangentReduction (l : Module.Dual W M.X) (hl : ∀ z, (ρ) (l (M.F z)) = 0) :
    Module.Dual k M.FrobeniusQuotient := by
  let : Module W k := Module.compHom k (ρ)
  let f : M.X →ₗ[W] k :=
    { toFun := fun x => (ρ) (l x)
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro a x
        change (ρ) (l (a • x)) = (ρ) a * (ρ) (l x)
        rw [map_smul, smul_eq_mul, map_mul] }
  let g := (LinearMap.range M.F).liftQ f (by rintro _ ⟨z,rfl⟩; exact hl z)
  refine { toFun := g, map_add' := map_add g, map_smul' := ?_ }
  intro a x
  obtain ⟨b,rfl⟩ := WittVector.constantCoeff_surjective p a
  change g ((ρ) b • x) = (ρ) b * g x
  rw [quotient_smul, map_smul]
  rfl

theorem cotangentReduction_apply (l : Module.Dual W M.X) (hl : ∀ z, (ρ) (l (M.F z)) = 0)
    (x : M.X) : cotangentReduction M l hl ((q) x) = (ρ) (l x) := rfl

theorem lift_cotangent (f : Module.Dual k M.FrobeniusQuotient) :
    ∃ l : Module.Dual W M.X, ∀ x, (ρ) (l x) = f ((q) x) := by
  let b := Module.Free.chooseBasis W M.X
  choose a ha using fun i => WittVector.constantCoeff_surjective p (f ((q) (b i)))
  refine ⟨b.constr W a, fun x => ?_⟩
  classical
  rw [← b.sum_repr x, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Module.Basis.constr_basis, smul_eq_mul, map_mul, ha, map_smul,
    ← quotient_smul, map_smul, smul_eq_mul]

theorem cotangentReduction_surjective (f : Module.Dual k M.FrobeniusQuotient) :
    ∃ (l : Module.Dual W M.X) (hl : ∀ z, (ρ) (l (M.F z)) = 0), cotangentReduction M l hl = f := by
  obtain ⟨l,hl⟩ := lift_cotangent M f
  have h (z : M.X) : (ρ) (l (M.F z)) = 0 := by
    have he : (q) (M.F z) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨z,rfl⟩
    rw [hl, he, map_zero]
  refine ⟨l,h,?_⟩
  ext x
  obtain ⟨z,rfl⟩ := (LinearMap.range M.F).mkQ_surjective x
  exact hl z

theorem cotangentReduction_eq_zero_iff (l : Module.Dual W M.X)
    (hl : ∀ z, (ρ) (l (M.F z)) = 0) :
    cotangentReduction M l hl = 0 ↔ ∀ z, (p : W) ∣ l z := by
  have he (z : M.X) : cotangentReduction M l hl ((q) z) = 0 ↔ (p : W) ∣ l z := by
    rw [cotangentReduction_apply, ← RingHom.mem_ker, WittVector.ker_constantCoeff,
      Ideal.mem_span_singleton]
  constructor
  · intro h z
    exact (he z).mp (DFunLike.congr_fun h _)
  · intro h
    ext x
    obtain ⟨z,rfl⟩ := (LinearMap.range M.F).mkQ_surjective x
    exact (he z).mpr (h z)

/-- The descended functional is functorial for integral maps inducing a specified
map on the Frobenius quotient. -/
theorem cotangentReduction_comp (a : M.X →ₗ[W] M.X)
    (a₀ : M.FrobeniusQuotient →ₗ[k] M.FrobeniusQuotient)
    (ha : ∀ z, (q) (a z) = a₀ ((q) z)) (l : Module.Dual W M.X)
    (hl : ∀ z, (ρ) (l (M.F z)) = 0) (hl' : ∀ z, (ρ) (l.comp a (M.F z)) = 0) :
    cotangentReduction M (l.comp a) hl' = (cotangentReduction M l hl).comp a₀ := by
  ext x
  obtain ⟨z,rfl⟩ := (LinearMap.range M.F).mkQ_surjective x
  rw [LinearMap.comp_apply, ← ha]
  rfl

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
