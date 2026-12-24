import Langlands.Endoscopy.Tempered.CriticalTransferStatement
import Langlands.Endoscopy.Parameter.GlobalGLLocalization

/-! # Matching the assembled blocks with the transferred joint fibre -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Filter WeakGlobalization Generic Parameter Parameter.GlobalGL Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality HeckeSpectrum

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ M

namespace CriticalRow
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {A : CuspidalData.{B}} {n : ℕ} {X Z : HeckeStage F}
    (D : HeckeParameter Z K A n) (T : HeckeTransfer X.U X.D Z.U Z.D)
    (φ : LinearParameters A n) (s r : FormalSum A.Class)

private theorem poly_blocks (h : φ.val.val = s + dual A s + r) (w : FinitePlace K) :
    D.poly φ.val.val w = D.poly s w * D.poly (dual A s) w * D.poly r w := by
  simp only [h, HeckeParameter.poly, Multiset.map_add, Multiset.prod_add]

private theorem radius_blocks (h : φ.val.val = s + dual A s + r) :
    HeckeParameter.radius K n (fun j => D.arch s j + D.arch (dual A s) j + D.arch r j) =
      D.t φ := by
  have coordinates : (fun j => D.arch s j + D.arch (dual A s) j + D.arch r j) =
      (fun j => Finset.univ.val.map (LinearParameters.shifted (D.weight φ j))) := by
    funext j
    rw [D.shifts]
    simp only [LinearParameters.coordinates, h, Multiset.add_bind, HeckeParameter.arch]
  rw [coordinates]
  simp [HeckeParameter.radius, LinearParameters.shifted, HeckeParameter.t,
    Langlands.TraceFormula.NormOneLeviInduction.imaginaryInfinitesimalNorm,
    Function.comp_def, List.sum_ofFn]

private theorem ordinary_separated [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (H : HeckeDiscrete X) (v : Place F) : X.D.Separated v := by
  constructor
  · rintro ⟨z,hz⟩ ⟨w,hw⟩
    dsimp only
    rw [H.central, Subgroup.mem_bot] at hz hw
    rw [H.central, hz, hw]
    simp [HeckeData.splice, HeckeData.awayPart]
  · intro x y
    rw [H.ordinary]
    rfl

private theorem levi (h : φ.val.val = s + dual A s + r) (hp : 0 < degree s)
    (he : GlobalGL.Elliptic A r) : D.LeviBlocks (D.t φ) (D.c φ) s r := by
  have hr : GlobalGL.SelfDual A r := by
    unfold GlobalGL.SelfDual dual
    exact (Multiset.map_congr (g := id) rfl he.2).trans (Multiset.map_id r)
  have hd : degree s + degree (dual A s) + degree r = n := by
    have hd := φ.val.property
    rw [h] at hd
    simpa only [degree, Multiset.map_add, Multiset.sum_add] using hd
  rw [degree_dual, ← two_mul] at hd
  refine ⟨hp, hd, hr, radius_blocks D φ s r h, D.bad φ, D.family φ, rfl, ?_⟩
  exact Eventually.of_forall fun v hv w x hx =>
    (D.satake φ v hv w x hx).trans (poly_blocks D φ s r h w.val)

private theorem transfer_iff (h : φ.val.val = s + dual A s + r) (sep : D.Separates)
    {S : Finset (FinitePlace F)} (b : X.U.CAAt X.D S) :
    T.transfer.val (classOf b) = D.c φ ↔ BlockMatch (X := X) D T s r b := by
  rw [T.transfer.property]
  constructor
  · rintro ⟨U, V, d, a, ed, ea, hm⟩
    have hd : X.U.almostEqual.r ⟨U, d⟩ ⟨S, b.val⟩ := Quotient.exact ed
    have ha : Z.U.almostEqual.r ⟨V, a⟩ ⟨D.bad φ, (D.family φ).val⟩ := Quotient.exact ea
    have hu : ∀ᶠ v in cofinite, v ∉ U := U.finite_toSet.compl_mem_cofinite
    have hv : ∀ᶠ v in cofinite, v ∉ V := V.finite_toSet.compl_mem_cofinite
    have ht : ∀ᶠ v in cofinite, v ∉ D.bad φ := (D.bad φ).finite_toSet.compl_mem_cofinite
    unfold HeckeTransfer.Matches at hm
    change ∀ᶠ v in cofinite, ∀ i j, d.value v i = b.val.value v j at hd
    change ∀ᶠ v in cofinite, ∀ i j, a.value v i = (D.family φ).val.value v j at ha
    unfold BlockMatch
    filter_upwards [hu, hv, ht, hd, ha, hm] with v u l t d' a' m hv' hb
    obtain ⟨x, y, z, hy, hz, ey, ez⟩ := m hv' u l
    refine ⟨x, y, z, hy, hz, ey.trans (d' u hb), fun w => ?_⟩
    exact (D.satake φ v t w z (ez.trans (a' l t))).trans (poly_blocks D φ s r h w.val)
  · intro hb
    refine ⟨S, D.bad φ, b.val, (D.family φ).val, rfl, rfl, ?_⟩
    unfold HeckeTransfer.Matches
    unfold BlockMatch at hb
    unfold HeckeParameter.Separates at sep
    filter_upwards [hb, sep] with v m p hv hs ht
    obtain ⟨x, y, z, hy, hz, ey, hpol⟩ := m hv hs
    refine ⟨x, y, z, hy, hz, ey, ?_⟩
    obtain ⟨z', ez'⟩ := Quotient.exists_rep ((D.family φ).val.value v ht)
    refine (p (fun k => hv (T.target k)) z z' ?_).trans ez'
    intro w
    exact (hpol w).trans ((D.satake φ v ht w z' ez').trans (poly_blocks D φ s r h w.val)).symm

end CriticalRow

open CriticalRow

theorem criticalTransfer :
    CriticalTransferStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,M} := by
  intro P E assembled deg Z Idx H D C' V₀ _ _ N a₀ J e φ G s r
  have h : φ.val.val = s + dual E.setting.C s + r := E.seed.trans assembled.induced
  refine ⟨ordinary_separated G.D, levi D φ s r h deg.glBounds.1 assembled.elliptic, ?_⟩
  intro sep S
  have tr := transfer_iff (X := G.X) D G.T φ s r h sep (S := S)
  refine ⟨tr, ?_⟩
  intro hS L a
  rw [radius_blocks D φ s r h]
  exact and_congr Iff.rfl (tr (L.family a))

end Langlands.Endoscopy.Tempered
