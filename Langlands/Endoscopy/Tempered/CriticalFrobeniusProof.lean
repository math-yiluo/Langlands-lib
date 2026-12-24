import Langlands.Endoscopy.Tempered.CriticalFrobeniusStatement

/-! # Localizing the standard matrices at a joint Hecke label -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Filter WeakGlobalization Generic Parameter Parameter.GlobalGL Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality HeckeSpectrum

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ M V₁

namespace CriticalRow

private theorem triangular_poly {n d m : ℕ} {P Q R : Polynomial ℂ}
    {A : Matrix (Fin n) (Fin n) ℂ} (h : TriangularBlocks d m P Q R A) :
    A.charpoly = P * Q * R := by
  obtain ⟨e, c, B, C, D, U, V, hA, hB, hC, hD⟩ := h
  rw [← Matrix.charpoly_units_conj c A, ← Matrix.charpoly_reindex e, hA,
    Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₂₁, hB, hC, hD]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {A : CuspidalData.{B}} {n : ℕ} {X Z : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeParameter Z K A n) (T : HeckeTransfer X.U X.D Z.U Z.D)
    (s r : FormalSum A.Class) {S : Finset (FinitePlace F)}
    (L : HeckeJoint X S) (a : L.pairs)
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (D₀ : EndoscopicDatum N a₀) {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* D₀.group)

private theorem of_charts
    (charts : ∀ᶠ v in cofinite, ∀ hv : v ∉ T.bad, v ∉ S →
      Nonempty (FrobeniusChart D T s r L a D₀ ξ v hv)) :
    BlockMatch (X := X) D T s r (L.family a) := by
  unfold BlockMatch
  filter_upwards [charts] with v charts' hv hs
  obtain ⟨C⟩ := charts' hv hs
  let g := (ξ C.u).val.1
  let M := T.embedding v hv
  have mem : (C.change g, Langlands.Stabilization.Global.frobenius) ∈ M.datum.group := by
    apply C.pull
    rw [← C.weil]
    exact (ξ C.u).property
  let x : M.datum.group := ⟨_, mem⟩
  let z : FrobeniusLift (Z.U.L v).toMatrixLGroup :=
    ⟨C.change g, M.datum.le mem, C.semisimple⟩
  refine ⟨x, C.auxiliary, z, Prod.ext (C.image x rfl) (M.overWeil x), rfl, ?_, ?_⟩
  · apply X.U.separates v (fun k => hv (T.source k))
    funext b
    exact (C.character b).symm.trans (L.satake a v hs b)
  · intro w
    let j := D.std.index v (fun h => hv (T.target h)) w
    let f := w.val.asIdeal.inertiaDeg (𝓞 F)
    have sub : (z.val.val ^ f).submatrix j j =
        (g.val ^ f).submatrix (C.coord ∘ j) (C.coord ∘ j) := by
      ext i k
      have he := C.entries (g ^ f) (j i) (j k)
      rw [map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at he
      exact he
    exact (congrArg Matrix.charpoly sub).trans (triangular_poly (C.blocks w))

private theorem ordinary_subset (B : HeckeDiscrete X) {Q : Type}
    (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q) (S : Finset (FinitePlace F)) (h : X.V ⊆ S)
    (a : (B.level S h).pairs) (ha : a ∈ (B.level S h).fibre (q ∘ classOf) t c) :
    (B.level S h).ordinaryParts B.reductive a ⊆ B.parts q t c := by
  intro p hp
  exact ⟨S, h, ⟨a, ha⟩, hp⟩

end CriticalRow

set_option maxHeartbeats 600000 in
theorem criticalFrobenius :
    CriticalFrobeniusStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,M,V₁} := by
  intro transfer P E assembled deg Z Idx H D C' V₀ _ _ N a₀ J e R₀ _ ξ sep φ G s r S h L a t charts
  have match' := CriticalRow.of_charts (X := G.X) D G.T s r L a (J.datum e.val) ξ charts
  obtain ⟨classes, fibres⟩ := (transfer E assembled deg J e).2.2 sep S
  have ha := (fibres h a).2 ⟨t, match'⟩
  refine ⟨(classes (L.family a)).2 match', ha, ?_⟩
  exact CriticalRow.ordinary_subset G.D G.T.transfer.val (D.t φ) (D.c φ) S h a ha

end Langlands.Endoscopy.Tempered
