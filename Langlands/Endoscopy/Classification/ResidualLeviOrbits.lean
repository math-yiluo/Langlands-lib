import Langlands.Endoscopy.Classification.ResidualOrbits
import Langlands.Endoscopy.Classification.ResidualPrincipal
import Langlands.HarmonicAnalysis.Distribution.RenardConvolutionAlgebraProof

/-! # Contraction of ordered Levi orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet Packet.BlockProjection ECR.Parabolic CoTempered.OrderedResidual
open scoped Classical
universe u v w i g r o a l

/-- The given rows determine a distribution. The index type may be infinite. -/
def Detected {X : Type*} [TopologicalSpace X] {I : Type*} (O : I → Distribution X)
    (θ : Distribution X) : Prop := ∀ f, (∀ j, O j f = 0) → θ f = 0

theorem Detected.functional {X : Type*} [TopologicalSpace X] {I : Type*}
    {O : I → Distribution X} {θ : Distribution X} (h : Detected O θ) :
    ∃ L : (I → ℂ) →ₗ[ℂ] ℂ, ∀ f, L (fun j => O j f) = θ f := by
  let A := LinearMap.pi O
  have le : LinearMap.ker A.rangeRestrict ≤ LinearMap.ker θ := by
    rw [LinearMap.ker_rangeRestrict]
    intro f hf
    exact h f (congrFun (LinearMap.mem_ker.mp hf))
  have onto : Function.Surjective A.rangeRestrict := by
    rintro ⟨_, f, rfl⟩
    exact ⟨f,rfl⟩
  let U := A.rangeRestrict.liftOfSurjective onto ⟨θ,le⟩
  obtain ⟨L,hL⟩ := U.exists_extend
  refine ⟨L,fun f => ?_⟩
  exact (LinearMap.congr_fun hL (A.rangeRestrict f)).trans
    (LinearMap.equivOfSurjective_apply onto le)

namespace Transfers.OrderedCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {s : A (B.P x).I} {Y : D.OrderedCuts x s}

private theorem pair_transport {G H G' H' : B.C.G} (e : G = G') (d : H = H')
    (f : B.S.ConnectedTest G) (k : B.S.ConnectedTest H) :
    transport B e d (SchwartzBruhat.tensor f.val k.val) =
      SchwartzBruhat.tensor (show B.S.ConnectedTest G' from e ▸ f).val
        (show B.S.ConnectedTest H' from d ▸ k).val := by
  subst G' H'
  rfl

theorem targetVector_eq (Y : D.OrderedCuts x s) (t : (D.E x s).Tests) (δ : Y.groupOrbits.Regular) :
    Y.targetVector t δ = Y.groupOrbits.target δ (pair t) := by
  apply congrArg (Y.groupOrbits.target δ)
  exact pair_transport (B := B) (congrArg ECR.Parameter.group (D.choice x s).pos.eq.symm)
    (congrArg ECR.Parameter.group (D.choice x s).neg.eq.symm) t.1 t.2

/-- Convert the common finite combination in `Descent` into a linear form
acting on both sets of orbital vectors. -/
theorem Descent.row (hd : Y.Descent) (p : Y.P) (z : Y.rows.Weyl p)
    (γ : (Y.leviOrbits p z).Regular) :
    ∃ R : (Y.groupOrbits.Regular → ℂ) →ₗ[ℂ] ℂ,
      (∀ f, B.S.Support (B.P x) s f → R (Y.sourceVector f) =
        (Y.ambient.cut p).leviGroup.orbital ((Y.leviOrbits p z).source γ)
          ((Y.ambient.cut p).constant f)) ∧
      ∀ t, R (Y.targetVector t) =
        (Y.leviOrbits p z).target γ (Y.constants (Y.rows.target p z) t) := by
  obtain ⟨c,hf,ht⟩ := hd p z γ
  let R : (Y.groupOrbits.Regular → ℂ) →ₗ[ℂ] ℂ :=
    ∑ δ ∈ c.support, c δ • LinearMap.proj δ
  refine ⟨R, fun f h => ?_, fun t => ?_⟩
  · rw [hf f h]
    simp only [R, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    rfl
  · rw [ht t]
    simp only [R, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, targetVector_eq]

end Transfers.OrderedCuts

open Transfers Transfers.PrincipalFactors
namespace ProperInduction.MatrixChart
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    {C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {s : A (B.P p.residual).I}
    (F : D.PrincipalFactors C.data x p.residual (pad p.keep s) s)
    (Y : D.OrderedCuts x (pad p.keep s)) (Z : D.OrderedCuts p.residual s)

/-- Apply a variable GL distribution in the twisted constant term and test
the result against the lower ordered orbital row. -/
def pairValue (h : (D.E x (pad p.keep s)).Tests) (δ : Z.groupOrbits.Regular)
    (Ω : Distribution (p.GLProduct T)) : ℂ :=
  let U := F.ct h.1
  (PrincipalFactors.index D x p.residual (pad p.keep s) s : ℂ)⁻¹ *
    ∑ j, weight D (C.gl.data Ω) x (pad p.keep s) (U.gl j) *
      Z.targetVector (U.rest j,(F.send h).2) δ

omit [SecondCountableTopology (B.group x).X] in
theorem pairValue_theta (h : (D.E x (pad p.keep s)).Tests) (δ : Z.groupOrbits.Regular) :
    pairValue F Z h δ C.theta = Z.targetVector (F.send h) δ := by
  let U := F.ct h.1
  let m := (PrincipalFactors.index D x p.residual (pad p.keep s) s : ℂ)⁻¹
  let G := (D.E p.residual s).split.pos.param.group
  let b : Fin U.n → SchwartzBruhat (B.Y.group G).X := fun j => (U.rest j).val
  let c := fun j => weight D C.data x (pad p.keep s) (U.gl j)
  let R : SchwartzBruhat (B.Y.group G).X →ₗ[ℂ] ℂ :=
    (target Z δ).comp (SchwartzBruhat.tensorBilinear.flip (F.send h).2.val)
  change m * ∑ j, c j * R (b j) = R (m • ∑ j, c j • b j)
  rw [map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- At a chosen Levi and Weyl term, the product formulas for orbital
integrals are required only for GL rows which determine the inducing trace. -/
structure LeviRows where
  cut : Y.P
  weyl : Y.rows.Weyl cut
  I : Z.groupOrbits.Regular → Type g
  gl : ∀ δ, I δ → Distribution (p.GLProduct T)
  detects : ∀ δ, Detected (gl δ) C.theta
  regular : ∀ δ, I δ → (Y.leviOrbits cut weyl).Regular
  ambient : ∀ δ j f, B.S.Support (B.P x) (pad p.keep s) f →
    (Y.ambient.cut cut).leviGroup.orbital ((Y.leviOrbits cut weyl).source (regular δ j))
      ((Y.ambient.cut cut).constant f) =
        Distribution.tensor (gl δ j) (source Z δ) (C.coords.constant f)
  pair : ∀ δ j h, (Y.leviOrbits cut weyl).target (regular δ j)
    (Y.constants (Y.rows.target cut weyl) h) = pairValue F Z h δ (gl δ j)

namespace LeviRows
variable {F Y Z} (R : LeviRows F Y Z)

/-- The target expression is linear in the GL distribution. -/
private theorem pairValue_read (h : (D.E x (pad p.keep s)).Tests) (δ : Z.groupOrbits.Regular)
    (L : (R.I δ → ℂ) →ₗ[ℂ] ℂ) (hL : ∀ f, L (fun j => R.gl δ j f) = C.theta f) :
    L (fun j => pairValue F Z h δ (R.gl δ j)) = pairValue F Z h δ C.theta := by
  let U := F.ct h.1
  let m := (PrincipalFactors.index D x p.residual (pad p.keep s) s : ℂ)⁻¹
  let v := fun k => Z.targetVector (U.rest k,(F.send h).2) δ
  let d := (D.choice x (pad p.keep s)).pos.factor
  let u := fun k => Character.weightedTest (C.gl.detTwist d.eta) (C.gl.smooth d.eta d.isCharacter)
    (C.gl.tests C.theta (U.gl k))
  have eq : (fun j => pairValue F Z h δ (R.gl δ j)) =
      m • ∑ k, v k • (fun j => R.gl δ j (u k)) := by
    funext j
    change m * ∑ k, R.gl δ j (u k) * v k = _
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact congrArg (m * ·) (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  rw [eq, map_smul, map_sum]
  simp only [map_smul, hL, smul_eq_mul]
  exact congrArg (m * ·) (Finset.sum_congr rfl fun k _ => mul_comm _ _)

include R in
/-- A single functional on all upper orbital vectors works on the two
constant terms at this lower regular parameter. -/
theorem row (hd : Y.Descent) (δ : Z.groupOrbits.Regular) :
    ∃ A : (Y.groupOrbits.Regular → ℂ) →ₗ[ℂ] ℂ,
      (∀ f, B.S.Support (B.P x) (pad p.keep s) f →
        A (Y.sourceVector f) = Z.sourceVector (C.residualMap f) δ) ∧
      (∀ h, A (Y.targetVector h) = Z.targetVector (F.send h) δ) := by
  obtain ⟨L,hL⟩ := (R.detects δ).functional
  choose V hV kV using fun j => hd.row R.cut R.weyl (R.regular δ j)
  refine ⟨L.comp (LinearMap.pi V),fun f hf => ?_,fun h => ?_⟩
  · change L (fun j => V j (Y.sourceVector f)) = _
    have he (j) := (hV j f hf).trans (R.ambient δ j f hf)
    simp_rw [he, Distribution.tensor_apply]
    rw [hL, ← Distribution.tensor_apply, Distribution.tensor_fubini]
    rfl
  · change L (fun j => V j (Y.targetVector h)) = _
    have he (j) := (kV j h).trans (R.pair δ j h)
    simp_rw [he]
    exact (R.pairValue_read h δ L hL).trans (pairValue_theta F Z h δ)

include R in
theorem orbitMap [∀ z, Small.{a} (D.L z).Coset]
    (hd : Y.Descent) (hy : Geometry Y) (hz : Geometry Z) (hp : F.PositiveTrace)
    (hn : ∀ k, (D.choice x (pad p.keep s)).neg.PrincipalImage D k) :
    Nonempty (C.OrbitMap D s) := by
  choose A ha hb using R.row hd
  exact ⟨⟨Y,Z,hy,hz,F.factors,F.send,fun h => F.linked hp h (hn _),LinearMap.pi A,
    fun f hf => funext fun δ => (ha δ f hf).symm, fun h => funext fun δ => (hb δ h).symm⟩⟩

end LeviRows
end ProperInduction.MatrixChart
end Langlands.Endoscopy.Classification.PacketTable
