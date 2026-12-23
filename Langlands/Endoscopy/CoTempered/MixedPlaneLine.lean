import Langlands.Endoscopy.CoTempered.MixedPlaneInduction
import Langlands.Endoscopy.Classification.BinaryParameter
import Langlands.Endoscopy.Classification.TensorCatalog

/-! # A doubled line on the split orthogonal plane -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Langlands.Correspondence Langlands.Weil.Local
open Parameter Parameter.LocalKind PacketCoordinates _root_.Matrix
open scoped Classical
universe t v k i g r o a u l w m
set_option maxHeartbeats 1900000

private theorem symmetricLine {G : Type*} [Group G] {n : ℕ} (ρ : G →* ComplexGL n)
    (hd : n = 1) (dual : IsConjugateSelfDual (.untwisted G) ρ) :
    HasParity (.untwisted G) ρ 1 := by
  subst n
  obtain ⟨A,hA⟩ := (conjugateDualityPairing _ _ _ _).mp dual
  refine ⟨.inl rfl,A,hA,fun x y => ?_⟩
  let e : Fin 1 → ℂ := fun _ => 1
  have eq (z : Fin 1 → ℂ) : z = z 0 • e := by
    funext j
    rw [Subsingleton.elim j 0]
    simp [e]
  change A x y = 1 * A y ((ρ 1).val *ᵥ x)
  rw [map_one, Units.val_one, one_mulVec, one_mul, eq x, eq y]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

/-- The sign condition at degree zero that suffices to apply the good-type
comparison at all the ranks of the split tower. -/
def LineParity (B : PacketTable.{t,v,k,i,g,r,o} K) : Prop :=
  ∀ x : Key K, x.G = Index.splitEven 0 → ∀ b, B.C.dim b = 1 → B.C.dualConj b = b →
    B.C.goodType (B.P x).group b

theorem LineParity.of_tensor {Y : Type m} [Group Y] [TopologicalSpace Y]
    {ρ : ∀ b, ARep nonarchimedean Y (B.C.dim b)} (M : B.TensorCatalog ρ) : LineParity B := by
  rintro ⟨G,h,ψ⟩ base b hd self
  change G = _ at base
  subst G
  apply (M.good _ b).mpr
  have dual := M.dual (Index.splitEven 0) h b
  rw [self] at dual
  exact symmetricLine _ hd dual.self

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} {P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)}

/-- In the exceptional case the original GL block itself has good type. -/
theorem InnerKeys.originalGood {j : Fin P.q.t} (D : InnerKeys P.q j) (range : StandardRange B)
    (parity : LineParity B) (base : D.base.G = Index.splitEven 0) (hd : B.C.dim (P.q.gl j) = 1) :
    B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) := by
  have hb : c.X.D.factors.b = 1 := Subtype.ext (length_one P j hd)
  have block : P.q.gl j = c.pres.gl c.T.j := by
    rw [P.gl', ← names.gl, names.swap _ (.inl rfl), hb]
  have chg : RankChange P.y.G P.q.residual.G := ⟨P.q.same,_,P.q.balance⟩
  have chg' : RankChange c.key.G P.y.G := by rw [P.group]; exact P.change
  rw [← block]
  exact (range.sign _ _ chg' _).mpr ((range.sign _ _ chg _).mpr
    ((range.sign _ _ D.change _).mpr (parity D.base base _ hd (P.q.selfDual j))))

private theorem sqTrace {n : ℕ} (A : ComplexGL n) (h : n = 1) :
    trace (A ^ 2).val = (trace A.val) ^ 2 := by
  subst n
  simp [pow_two, trace_fin_one, Matrix.mul_apply]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{t} p) (e : ReciprocityCandidate F)

/-- A doubled line has a single weight. This follows already from the
character on a Weil element and its square. -/
theorem selfInverse {B : PacketTable.{t,v,k,i,g,r,o} (none : Option (Quadratic (localWeilGroup F)))}
    (ψ : (binaryIndex F).Param) (χ : QuasiCharacter F) (hw : BinaryWeight F e ψ χ)
    (pres : B.Presents ((binaryIndex F).key ψ)) (b : B.C.Block) (dim : B.C.dim b = 1)
    (dbl : (B.P ((binaryIndex F).key ψ)).blocks = {b} + {b}) : χ = χ⁻¹ := by
  obtain ⟨A,hA,tr⟩ := pres.1
  obtain ⟨E,hE,diagonal⟩ := hw
  obtain ⟨C,hC⟩ := Quotient.exact (hA.trans hE.symm)
  change ComplexGL 2 at C
  change ARep nonarchimedean (localWeilGroup F) 2 at A
  let μ : localWeilGroup F →* ComplexGL (B.C.dim b) :=
    (B.block (binaryIndex F) rfl b).val.comp
      ⟨⟨fun w => ((w,1),1),rfl⟩,by intro x y; exact Prod.ext (Prod.ext rfl (one_mul _).symm) (one_mul _).symm⟩
  have formula (w : localWeilGroup F) :
      (χ (reciprocityHom F e w) : ℂ) + (χ (reciprocityHom F e w) : ℂ)⁻¹ = 2 * trace (μ w).val := by
    have eq : C * A.val ((w,1),1) * C⁻¹ = E.val ((w,1),1) := by
      rw [show C * A.val ((w,1),1) = E.val ((w,1),1) * C from hC _, mul_inv_cancel_right]
    have ht := tr ((w,1),1)
    change trace (A.val ((w,1),1)).val = _ at ht
    rw [← trace_units_conj C, ← Units.val_mul, ← Units.val_mul, eq, diagonal, trace_fin_two_of, dbl] at ht
    rw [ht, two_mul]
    simp [μ]
    rfl
  apply DFunLike.ext
  intro t
  apply Units.ext
  obtain ⟨w,rfl⟩ := reciprocityHom_surjective F e t
  change (χ (reciprocityHom F e w) : ℂ) = ((χ (reciprocityHom F e w))⁻¹ : ℂˣ).val
  rw [Units.val_inv_eq_inv_val]
  have h := formula (w ^ 2)
  rw [map_pow, map_pow, Units.val_pow_eq_pow_val, ← inv_pow, map_pow, sqTrace _ dim] at h
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination 2 * h - congrArg (fun z : ℂ => z ^ 2) (formula w)

end Langlands.Endoscopy.CoTempered.MixedPlane
