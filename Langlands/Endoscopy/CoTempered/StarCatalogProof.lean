import Langlands.Endoscopy.CoTempered.StarCatalog
import Langlands.LinearAlgebra.FiniteSimpleTrace

/-! # Recognition and linear independence of Arthur block characters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open scoped Classical MonoidAlgebra
universe t v k i g r o s

namespace StarCatalog
variable {U : Type t} [Group U] [TopologicalSpace U]

private theorem class_eq {n m : ℕ} (P : ARep nonarchimedean U n)
    (Q : ARep nonarchimedean U m)
    (e : (matrixObject P.val).representation.asModule ≃ₗ[ℂ[ASource nonarchimedean U]]
      (matrixObject Q.val).representation.asModule) :
    (⟨n, aClassOf P⟩ : Σ d, AClass nonarchimedean U d) = ⟨m, aClassOf Q⟩ := by
  have h : n = m := by
    let f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) :=
      (matrixObject P.val).representation.asModuleEquiv.symm.trans
        ((e.restrictScalars ℂ).trans (matrixObject Q.val).representation.asModuleEquiv)
    simpa only [Module.finrank_pi, Fintype.card_fin] using f.finrank_eq
  subst m
  congr 1
  apply Quotient.sound
  let ρ := (matrixObject P.val).representation
  let σ := (matrixObject Q.val).representation
  let f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    ρ.asModuleEquiv.symm.trans ((e.restrictScalars ℂ).trans σ.asModuleEquiv)
  let L := LinearMap.GeneralLinearGroup.ofLinearEquiv f
  let R : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv'
  refine ⟨Units.map R.symm.toMonoidHom L, fun z => Units.ext ?_⟩
  change R.symm L.val * (P.val z).val = (Q.val z).val * R.symm L.val
  apply R.injective
  rw [map_mul, map_mul, R.apply_symm_apply]
  apply LinearMap.ext
  intro v
  change σ.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ z v))) =
    σ z (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm v)))
  have he (v : (matrixObject P.val).obj) :
      σ.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ z v))) =
        σ z (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm v))) := by
    rw [ρ.asModuleEquiv_symm_map_rho, e.map_smul, σ.asModuleEquiv_map_smul, σ.asAlgebraHom_of]
  exact he v

private def algTrace {n : ℕ} (P : ARep nonarchimedean U n)
    (r : ℂ[ASource nonarchimedean U]) : ℂ :=
  LinearMap.trace ℂ (matrixObject P.val).obj ((matrixObject P.val).representation.asAlgebraHom r)

private theorem algTrace_of {n : ℕ} (P : ARep nonarchimedean U n) (z : ASource nonarchimedean U) :
    algTrace P (MonoidAlgebra.of ℂ _ z) = Matrix.trace (P.val z).val := by
  rw [algTrace, Representation.asAlgebraHom_of]
  exact Matrix.trace_toLin'_eq _

private theorem algTrace_module {n : ℕ} (P : ARep nonarchimedean U n)
    (r : ℂ[ASource nonarchimedean U]) :
    LinearMap.trace ℂ (matrixObject P.val).representation.asModule
      (DistribSMul.toLinearMap ℂ (matrixObject P.val).representation.asModule r) = algTrace P r := by
  rw [← LinearMap.trace_conj' _ (matrixObject P.val).representation.asModuleEquiv]
  rfl

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

private theorem base_independent (A : PacketCoordinates B) :
    LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block A.base.G A.base.field_eq b).val z).val) := by
  rw [linearIndependent_iff']
  intro S c hc j hj
  let ρ := B.block A.base.G A.base.field_eq
  let G := ASource nonarchimedean A.base.G.Weil
  let M := fun b : S => (matrixObject (ρ b.val).val).representation.asModule
  have : ∀ b : S, IsSimpleModule ℂ[G] (M b) := fun b =>
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp (A.simple b.val)
  have hne : Pairwise (fun b d : S => ¬ Nonempty (M b ≃ₗ[ℂ[G]] M d)) := by
    rintro b d h ⟨e⟩
    exact h (Subtype.ext (A.faithful (class_eq (ρ b.val) (ρ d.val) e)))
  refine FiniteSimpleTrace.eq_zero_of_sum_trace_eq_zero (A := ℂ[G]) M hne
    (fun b => c b.val) ?_ ⟨j, hj⟩
  intro r
  trans ∑ b : S, c b.val * algTrace (ρ b.val) r
  · exact Finset.sum_congr rfl fun b _ => congrArg (c b.val * ·) (algTrace_module (ρ b.val) r)
  rw [show (Finset.univ : Finset S) = S.attach from rfl,
    Finset.sum_attach S (fun b => c b * algTrace (ρ b) r)]
  induction r using MonoidAlgebra.induction_on with
  | of z =>
    trans ∑ b ∈ S, c b * Matrix.trace ((ρ b).val z).val
    · exact Finset.sum_congr rfl fun b _ => congrArg (c b * ·) (algTrace_of (ρ b) z)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ρ] using congrFun hc z
  | add r s hr hs =>
    simp only [algTrace, map_add, mul_add, Finset.sum_add_distrib] at hr hs ⊢
    rw [hr, hs, add_zero]
  | smul c r hr =>
    simp only [algTrace, map_smul, mul_smul_comm, ← Finset.smul_sum] at hr ⊢
    rw [hr, smul_zero]

variable {W : Type s} [Group W] [TopologicalSpace W]
    {ρ : ∀ b, ARep nonarchimedean W (B.C.dim b)} (M : B.BlockModels ρ)

private theorem toCommon (x : Key K) (b : B.C.Block) (w : x.G.Weil) (d a : SL₂) :
    Matrix.trace ((B.block x.G x.field_eq b).val ((w,d),a)).val =
      Matrix.trace ((ρ b).val ((M.weil x.G x.field_eq w,d),a)).val := by
  simpa only [MulEquiv.symm_apply_apply] using
    M.trace x.G x.field_eq b (M.weil x.G x.field_eq w) d a

include M in
private theorem independent (A : PacketCoordinates B) (x : Key K) :
    LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val) := by
  rw [linearIndependent_iff']
  intro S c hc
  apply linearIndependent_iff'.mp (base_independent A) S c
  funext ⟨⟨w,d⟩,a⟩
  have h := congrFun hc (((M.weil x.G x.field_eq).symm
    (M.weil A.base.G A.base.field_eq w),d),a)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h ⊢
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h
  rw [toCommon M A.base, M.trace]

private theorem catalog (A : PacketCoordinates B) (h : GroundCompatible M) :
    BlockTraceCatalog B := by
  intro x y b c
  constructor
  · rintro rfl w w' hw d a
    rw [toCommon M x, toCommon M y, (h x y w w').mp hw]
  · intro e
    apply (independent M A x).injective
    funext ⟨⟨w,d⟩,a⟩
    let w' := (M.weil y.G y.field_eq).symm (M.weil x.G x.field_eq w)
    have hw : ground x.G w = ground y.G w' :=
      (h x y w w').mpr (MulEquiv.apply_symm_apply _ _).symm
    exact (e w w' hw d a).trans ((M.trace y.G y.field_eq c _ d a).trans
      (toCommon M x c w d a).symm)

end StarCatalog

/-- Trace recognition and independence for all keys of the packet table. -/
theorem starCatalog : StarCatalogStatement.{t,v,k,i,g,r,o,s} := by
  intro V _ _ K B A W _ _ ρ M h
  exact ⟨StarCatalog.catalog M A h, StarCatalog.independent M A⟩

end Langlands.Endoscopy.CoTempered
