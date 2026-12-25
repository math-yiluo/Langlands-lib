import Langlands.Endoscopy.CoTempered.StarFieldSwap
import Langlands.Endoscopy.Classification.LocalFactorsProof

/-! # Constructing the common-field Jacquet comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open scoped Classical
universe u g r i o w t v k a l s

section
open Parameter.LocalKind MainDiagram
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {Y : Type u} [Group Y] [TopologicalSpace Y]
    {ρ : ∀ b, ARep nonarchimedean Y (B.C.dim b)}

/-- Block models detect triviality on the Deligne factor. -/
private theorem deligne_trivial_iff (R : B.BlockModels ρ) (x : Key K) (b : B.C.Block)
    (d : SL₂) :
    (ρ b).val ((1,d),1) = 1 ↔ (B.block x.G x.field_eq b).val ((1,d),1) = 1 := by
  obtain ⟨A, hA⟩ := R.compare x.G x.field_eq b
  have he := hA 1 d 1
  rw [map_one] at he
  constructor
  · intro h
    rw [h, Units.val_one, Matrix.toLin'_one] at he
    apply Units.ext
    apply Matrix.toLin'.injective
    apply A.conj.injective
    rw [← he, Units.val_one, Matrix.toLin'_one, LinearEquiv.conj_id]
  · intro h
    apply Units.ext
    apply Matrix.toLin'.injective
    rw [he, h, Units.val_one, Matrix.toLin'_one, LinearEquiv.conj_id]

/-- The residual key of a presentation of a co-tempered key is co-tempered. -/
private theorem residual_coTempered (R : B.BlockModels ρ) {x : Key K} (p : B.Presentation x)
    (hx : B.Presents x) (hr : B.Presents p.residual) (hc : x.G.CoTempered x.ψ) :
    p.residual.G.CoTempered p.residual.ψ := by
  apply (B.coTempered_iff_blocks _ hr).mpr
  intro b hb d
  rw [← deligne_trivial_iff R, deligne_trivial_iff R x]
  apply (B.coTempered_iff_blocks _ hx).mp hc b _ d
  rw [p.blocks]
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
end

/-- Bijectivity of the tempered pairings in range gives injectivity at a
tempered key of bounded degree. -/
private theorem injectiveAt {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) (G : Index (Quadratic V))
    (bij : ∀ H : Index (Quadratic V), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
      (L.table H.extension).PairingBijection (H.key φ))
    {K : Option (Quadratic V)} (x : Key K) (hx : x.G.degree ≤ G.degree)
    (ht : x.G.Tempered x.ψ) : Function.Injective ((L.table K).packet x).pairing := by
  obtain ⟨H,rfl,φ⟩ := x
  exact (bij H hx φ ht).1

set_option maxHeartbeats 3000000 in
theorem starFieldSwap : StarFieldSwapStatement.{u,g,r,i,o,w,t,v,k,a,l,s} := by
  intro lem V _ _ L G bij U assigned F coords Λ S A closed component W _ emb c surj
  let B := L.table G.extension
  obtain ⟨σ,hσ,_,he,_⟩ := lem.exchange A.M coords closed
  let M : StarFieldModels (c.X.D.factors.place c.T.base) B := c.inRange.2.1.1.symm ▸ A.M
  let name := (Equiv.ofBijective c.blocks.basis ⟨c.blocks.basis.injective,surj⟩).symm
  let labels := M.temperedLabels σ name c.X.block
  obtain ⟨cat,hi,ht,Z,hZ,hb⟩ := lem.labels c M σ coords (L.presents _) he surj
  refine ⟨labels,Z,cat,ht,hZ,hb,?_⟩
  intro T hT
  have hx := c.inRange.1
  have hr := (residualBound c.pres).trans hx.bound
  have co := residual_coTempered A.M.models c.pres (L.presents _ _) (L.presents _ _) hx.2
  let X := U.source c.key hx.bound hx.2
  let Y := U.source c.pres.residual hr co
  have temp (x : Key G.extension) (h : x.G.Tempered x.ψ)
      (e : StarCoordinates c.X.D.factors x.G c.T.base) :
      Nonempty (TemperedBlockLabels T.L c.blocks.basis x e) := by
    rw [hT]
    exact (ht x).2 h e
  obtain ⟨tx⟩ := temp X.swap.original X.swap.tempered c.T.field
  obtain ⟨ty⟩ := temp Y.swap.original Y.swap.tempered c.T.field₀
  obtain ⟨D,hI,hY,hU,_,hg,hm,hamb⟩ := lem.joint lem.weights lem.ambient lem.names lem.swap lem.rows
    c T U.J (F.bases c.key hx.bound hx.2) (F.bases c.pres.residual hr co) σ
    (assigned _ _ _) (assigned _ _ _) (L.presents _) cat hi he
    (component σ hσ _ _ _) (component σ hσ _ _ _) ty tx
    (F.reads _ _ _) (F.reads _ _ _) emb
    (fun j => F.agrees _ _ _ _ _ _ _ _ (c.pres.keeps j))
    (fun _ => injectiveAt L G bij X.swap.original hx.bound X.swap.tempered)
  exact ⟨co,D,hI,hY,hU,hg,hm,hamb⟩

end Langlands.Endoscopy.CoTempered
