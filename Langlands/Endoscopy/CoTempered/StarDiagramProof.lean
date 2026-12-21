import Langlands.Endoscopy.CoTempered.StarDiagram

/-! # Restriction of the two paths to the selected standard module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification MainDiagram PairedExtension
open scoped Classical

universe u g r i o t v k a l w h j m n

private theorem sorted_surjective {X : StarData.{u,g,r,i,o}} (A : SortedModel X)
    (hs : Function.Surjective A.ι) : Function.Surjective A.into := by
  have he : A.ι.toLinearMap.comp A.pr.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hs y
    exact congrArg A.ι (A.split x)
  intro f
  refine ⟨A.out f, ?_⟩
  change A.residualMap A.ι (A.standard (A.standard.symm (A.residualMap A.pr f))) = f
  rw [show ∀ t, A.standard (A.standard.symm t) = t from A.standard.toLinearEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let v : TensorProduct ℂ A.U A.Y := f.1.1 x
  change TensorProduct.map LinearMap.id A.ι.toLinearMap
    (TensorProduct.map LinearMap.id A.pr.toLinearMap v) = v
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, he, LinearMap.id_comp, TensorProduct.map_id]
  rfl

set_option maxHeartbeats 1800000 in
theorem starDiagram : StarDiagramStatement.{u,g,r,i,o,t,v,k,a,l,w,h,j,m,n} := by
  intro app selected classicalDiagram scalar V _ _ L G ψ packet p N y X _ _ K Λ S ρ H paired C atY paths
  obtain ⟨head, nz, mult, compl, same⟩ := app X C.maps C.column C.Q C.opposite C.jacquet
    C.reorder C.factors
  have spec : C.maps.Specialization := selected X C.maps C.column rfl head nz mult compl same
    (C.decomp.stages C.column paired C.trivial) rfl C.even C.odd
  have surj : Even X.b → Function.Surjective C.maps.into :=
    fun hb => sorted_surjective C.middle.model (C.middle.even hb)
  obtain ⟨dual,Y,hy,ψ₁,img,hw,A,Z,reflec,inj,F,charts,J,ident,T,_,_,q₀,models,s,z,
    ht,hv,hp,reg,upper,P,Q,w₂,U,_,_,_,order,ν,b,closed,conv,regular,models',P',L₀,N₀,O,
    reflection,M₀,_,_,P₀,w₀,I,μ,n₂,τ₂,hw₁,hw₀,line⟩ := paths
  have wt : weight (L.table G.extension) p.residual
      (((L.table G.extension).packet p.residual).toSupport y.1) ≠ 0 := by
    rw [← atY.inducing]
    exact hw
  have result := classicalDiagram L G ψ packet p N y X K C.maps atY spec surj dual Y hy ψ₁ img
    wt A Z reflec inj F charts J ident q₀ models s z ht hv hp reg upper order ν b closed conv
    regular models' reflection w₀ I μ τ₂ hw₁ hw₀ line
  obtain ⟨comm, _, c, ext, _, _, eqn, _⟩ := result
  exact ⟨spec, comm, scalar C.maps spec c ext eqn, fun he => ⟨spec, he, c, ext, eqn⟩⟩

end Langlands.Endoscopy.CoTempered
